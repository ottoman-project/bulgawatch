"""Build both bulk readers, alternate them on one MP4, and save the row traces."""
import argparse
import json
import os
from pathlib import Path
import shutil
import statistics
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
QUEUE_MODES = {"batch": "0", "compact": "1", "reuse": "2"}


def module_imports(source):
    paths = (source / "module-paths.txt").read_text().splitlines()
    return [arg for path in paths for arg in ("-I", source / path)]


def select_cadence(source):
    p = source / "codecs/avc/avc.yugo"
    code = p.read_text()
    for before, after in [
        ("struct Publication {", "struct Publication {\n    var interval: Int = 0"),
        ("mb+2*cols", "mb+self.interval"),
        ("publication.next = core.min(2*cols,end)",
         "unsafe { publication.interval = cols*bw_row_step() }; publication.next = core.min(publication.interval,end)"),
    ]:
        assert code.count(before) == 1
        code = code.replace(before, after)
    p.write_text('@extern("C") unsafe func bw_row_step() -> Int\n' + code)


def apply_patch(snapshot, text):
    subprocess.run(["patch", "-p1"], input=text, cwd=snapshot, text=True, check=True)


def set_window_budget(src, mib):
    path = src / "codecs/avc/avc.yugo"
    code = path.read_text()
    expression = "return per_mb*self.cols_*self.rows_ <= "
    check = expression + "134217728"
    assert code.count(check) == 1
    path.write_text(code.replace(check, expression + str(mib * 1024**2)))


def build(work, compiler, cadence, demand, workers=False, workspace_mib=128, compact=False):
    snapshot = Path(tempfile.mkdtemp(prefix="snapshot-", dir=work))
    shutil.copytree(ROOT / "src", snapshot / "src")
    instrumentation = (HERE / "instrument.patch").read_text()
    control = ROOT / "src"
    flags = []
    if demand:
        apply_patch(snapshot, (HERE / "demand.patch").read_text())
        sources = [("control-fixed", control), ("control-demand", snapshot / "src")]
        waits = instrumentation[instrumentation.index("diff --git a/src/codecs/common/codec_row_progress.yugo "):]
        for policy, source in sources.copy():
            traced = snapshot / policy
            shutil.copytree(source, traced / "src")
            apply_patch(traced, waits)
            sources.append((policy.replace("control-", "trace-"), traced / "src"))
    else:
        if compact:
            apply_patch(snapshot, (HERE / "compact.patch").read_text())
            control = Path(shutil.copytree(snapshot / "src", snapshot / "control-src"))
            flags.append("-DBW_COMPARE_COMPACT")
        apply_patch(snapshot, instrumentation)
        if workers or compact:
            apply_patch(snapshot, (HERE / "workers.patch").read_text())
            if compact:
                apply_patch(snapshot, (HERE / "compact-trace.patch").read_text())
            if workspace_mib != 128:
                control = Path(shutil.copytree(control, snapshot / "control-src"))
                set_window_budget(control, workspace_mib)
                set_window_budget(snapshot / "src", workspace_mib)
        if cadence:
            control = Path(shutil.copytree(control, snapshot / "control-src"))
            select_cadence(control)
            select_cadence(snapshot / "src")
            flags.append("-DBW_COMPARE_CADENCE")
        sources = [("control", control), ("trace", snapshot / "src")]
    obj = work / "trace.o"
    subprocess.run(["cc", "-O2", "-std=c11", *flags, "-c", HERE / "trace.c", "-o", obj], check=True)
    for name, source in sources:
        subprocess.run([compiler, "--validation-cache=off", "-O2", *module_imports(source),
                        "--link-object", obj, "-o", work / name, HERE / "decode.yugo"],
                       cwd=work, check=True)
    if demand:
        probe = work / "waiters"
        subprocess.run([compiler, "--validation-cache=off", "-O2", *module_imports(snapshot / "src"),
                        "-o", probe, HERE / "waiters.yugo"], cwd=work, check=True)
        subprocess.run([probe], cwd=work, timeout=20, check=True)


def run_reader(args, work, env):
    with subprocess.Popen(args, cwd=work, env=env, stdout=subprocess.PIPE) as child:
        output = child.stdout.read()
        _, status, usage = os.wait4(child.pid, 0)
        child.returncode = os.waitstatus_to_exitcode(status)
        if child.returncode:
            raise subprocess.CalledProcessError(child.returncode, args, output)
    rss_mib = usage.ru_maxrss / (1024**2 if sys.platform == "darwin" else 1024)
    return output, usage.ru_utime + usage.ru_stime, rss_mib


def measure(work, clip, rounds, executable=None, demand=False, compact=False, reuse=False):
    dest = work / clip.stem
    names = ["control", "trace"]
    if executable:
        dest = dest / executable
        if compact:
            names = ["compact", "reuse"] if reuse else ["batch", "compact"]
        else:
            names = ["fixed", "demand"] if demand else ["2", "1"]
    dest.mkdir(parents=True)
    results = []
    expected = None
    for index in range(rounds + 1):
        order = names if index % 2 else names[::-1]
        for run, name in enumerate(order if index == 0 else order + order[::-1]):
            env = os.environ.copy()
            env.pop("BULGA_ROW_TRACE", None)
            if compact:
                env["BW_COMPACT"] = QUEUE_MODES[name]
            elif executable and not demand:
                env["BULGA_ROW_STEP"] = name
            binary = executable or name
            if binary == "trace" and index:
                env["BULGA_ROW_TRACE"] = str(dest / f"{index}-{run}.bin")
            if demand:
                binary = f"{executable}-{name}"
            output, cpu, rss_mib = run_reader([work / binary, clip], work, env)
            frames, checksum, elapsed = map(int, output.split())
            if expected is None:
                expected = frames, checksum
            if frames <= 0 or (frames, checksum) != expected:
                raise ValueError(f"decoded output mismatch: {frames}, {checksum}, expected {expected}")
            if index:
                results.append(dict(round=index, run=run, name=name, ns=elapsed, cpu=cpu, rss_mib=rss_mib))
    (dest / "timing.json").write_text(json.dumps(dict(frames=frames, checksum=checksum,
                                                     clip=str(clip), runs=results), indent=2))
    def paired(metric):
        for i in range(1, rounds + 1):
            yield [statistics.mean(v[metric] for v in results if v["name"] == name and v["round"] == i)
                   for name in names]

    if not demand and not compact:
        elapsed = statistics.median(t / c - 1 for c, t in paired("ns"))
        print(f"{dest.name}, {frames} frames {checksum:#x}, paired time change "
              f"({names[1]} vs {names[0]}) {elapsed:+.1%}", flush=True)
        return
    rate = statistics.median(c / t - 1 for c, t in paired("ns"))
    cpu_change = statistics.median(t / c - 1 for c, t in paired("cpu"))
    print(f"{clip.stem} {dest.name}, {frames} frames {checksum:#x}, {names[1]} vs {names[0]} "
          f"paired throughput {rate:+.2%}, process CPU time {cpu_change:+.2%}", flush=True)
    if compact:
        delta = statistics.median(t - c for c, t in paired("rss_mib"))
        print(f"Median paired peak RSS change {delta:+.1f} MiB", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work", type=Path, help="diagnostic output directory")
    parser.add_argument("clip", type=Path, nargs="+")
    parser.add_argument("--compiler", type=Path, default=ROOT / "build/toolchain/bin/yugoc")
    parser.add_argument("--rounds", type=int, default=5)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--compare-cadence", action="store_true", help="pair one-row and two-row runs of each executable")
    group.add_argument("--compare-demand", action="store_true", help="compare fixed and request-driven publication")
    group.add_argument("--compare-compact", action="store_true", help="compare fixed 4K batches and the bounded rolling prototype")
    group.add_argument("--compare-reuse", action="store_true", help="compare the rolling queue with and without recycling published references")
    group.add_argument("--fixed-workers", action="store_true", help="trace fixed batches of single-slice pictures on a four-worker decoder")
    parser.add_argument("--workspace-mib", type=int, choices=(128, 192), default=128,
                        help="fixed-window workspace budget for the worker experiment (MiB)")
    args = parser.parse_args()
    if args.rounds < 1:
        parser.error("at least one measured round is required")
    if args.workspace_mib != 128 and not args.fixed_workers:
        parser.error("--workspace-mib requires --fixed-workers")
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    compact = args.compare_compact or args.compare_reuse
    build(work, args.compiler.resolve(), args.compare_cadence, args.compare_demand,
          args.fixed_workers, args.workspace_mib, compact)
    for clip in args.clip:
        clip = clip.resolve(strict=True)
        if args.compare_cadence or args.compare_demand or compact:
            measure(work, clip, args.rounds, "control", args.compare_demand, compact, args.compare_reuse)
            measure(work, clip, min(args.rounds, 3), "trace", args.compare_demand, compact, args.compare_reuse)
        else:
            measure(work, clip, args.rounds)


if __name__ == "__main__":
    main()
