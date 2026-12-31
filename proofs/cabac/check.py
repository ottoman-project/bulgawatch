#!/usr/bin/env python3
"""Prove with HOL4 that the ARM64 CABAC kernels and the plain Yugo engine decode as H.264 9.3 says.

usage: check.py [--yugo DIR] [--fresh] [--jobs N] [--heap MB]    (DIR: a Yugo checkout with its proof backends built)
Each job uses up to --heap megabytes. Use fewer jobs when other programs need the memory.

The two halves can run on different computers. `check.py --export-only` needs Yugo and takes seconds. Copy this folder,
then `check.py --prove-only --hol DIR` needs only Python and HOL4, built and prepared as Yugo's documentation says.
"""
import argparse, filecmp, os, pathlib, re, shutil, subprocess, sys

HERE = pathlib.Path(__file__).resolve().parent
BUILD = HERE / "build"
STEPS = "YugoArm8StepsScript.sml"
PARTS = 6
THEOREMS = [("CabacCorrect", "decode_bin_decodes"), ("CabacCorrect", "decode_bin_equiv")] + [
    ("CabacReserve", "reserve_%d_%s" % (limit, kind)) for limit in (27, 41, 48) for kind in ("decodes", "equiv")] + [
    ("CabacScanCorrect", "scan_decodes"),
    ("CabacBypass", "bypass_decodes"), ("CabacBypass", "terminate_decodes"), ("CabacWindowBypass", "window_bypass_decodes"),
    ("CabacRead", "read_runs"), ("CabacStart", "start_decodes"), ("CabacDecision", "decision_decodes"),
    ("CabacDecision", "bypass_valid"), ("CabacDecision", "terminate_valid"),
    ("CabacFlags", "three_flags_decode"), ("CabacFlags", "flag_pair_decodes"), ("CabacUnit", "signed_unit_decodes"),
    ("CabacBypasses", "bypass_bits_decode"), ("CabacBypasses", "bypasses_valid"),
    ("CabacHandover", "open_window_decodes"), ("CabacHandover", "level_window_decodes"), ("CabacHandover", "finish_decodes"),
    ("CabacHandover", "finish_idle"), ("CabacScanHandover", "significance_decodes")]

def run(command, cwd, **options):
    result = subprocess.run([str(c) for c in command], cwd=cwd, stdin=options.pop("stdin", subprocess.DEVNULL),
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, **options)
    if result.returncode: sys.exit("%s failed:\n%s" % (command[0], result.stdout[-4000:]))
    return result.stdout

def update(source, target):
    if not target.exists() or not filecmp.cmp(source, target, shallow=False): shutil.copyfile(source, target)

def write(path, content):
    path.parent.mkdir(exist_ok=True)
    if path.is_symlink(): path.unlink()  # never write through a link into the player's source
    if not path.exists() or path.read_text() != content: path.write_text(content)

def copy_engine():
    """The exporter needs constant tables and core.load_be. The pinned player
        compiler lacks core.load_be, so substitute it here for the equivalent
        bounds-checked big-endian reads."""
    load = r"bits\.from_big\(raw\.read_value<(u32|u64)>\((\w+), ?at: ?([^()]+)\)\)"
    for folder, name, loads, tables in (("common", "cabac", 1, 0), ("common", "codec_bits", 3, 0), ("common", "cabac_tables", 0, 2),
                                        ("avc", "avc_cabac_scan", 1, 0)):
        text = (HERE / ("../../src/codecs/%s/%s.yugo" % (folder, name))).read_text()
        text, found = re.subn(load, r"core.load_be<\1>(\2, at: \3)", text)
        text, constants = re.subn(r"^public let (?=\w+: \[u8; 256\] = \[)", "public const ", text, flags=re.M)
        if (found, constants) != (loads, tables): sys.exit("%s.yugo has changed: check how it is copied" % name)
        for module in ("bits", "raw"):
            if not re.search(r"(?<![\w.])%s\." % module, text): text = text.replace("import %s\n" % module, "")
        write(HERE / "src" / name / (name + ".yugo"), "// Written by check.py from the player's source.\n" + text)

def prove_steps(hol, exported, generated, holmake):
    """Prove the exported theorems about single instructions.

    arm8_stepLib derives the semantics of every instruction when it is loaded, and Yugo's HOL4 records
    the proof inside every theorem. That takes gigabytes and many minutes. So use a copy that drops those
    records, load it once into a heap image, and prove the instructions in parts that share the image.
    The kernel has checked each theorem before its record is dropped, so nothing new is trusted."""
    text = (hol / "examples/l3-machine-code/arm8/step/arm8_stepLib.sml").read_text()
    steps = (exported / STEPS).read_text()
    header = "structure arm8_stepLib :> arm8_stepLib ="
    derive = "fun EV l = utilsLib.STEP (datatype_thms, st) (l @ thms)"
    if text.count(header) != 1 or text.count(derive) != 1: sys.exit("arm8_stepLib has an unknown layout")
    calls = re.findall(r'^val _ = ym_step "([0-9a-f]{8})";\n', steps, re.M)
    first = steps.index('val _ = ym_step "'); last = steps.index("val _ = export_theory")
    if (steps[first:last] != "".join('val _ = ym_step "%s";\n' % c for c in calls)
            or "arm8_stepLib.arm8_step_hex" not in steps or 'new_theory "YugoArm8Steps"' not in steps):
        sys.exit("the exported instruction theorems have an unknown layout")
    include = "INCLUDES = $(HOLDIR)/examples/l3-machine-code/arm8/step"
    library = BUILD / "steplib"; heap = library / "lean.heap"
    write(library / "lean_stepLib.sml", text.replace(header, "structure lean_stepLib =").replace(derive,
        "fun forget ths = (List.app Thm.delete_proof ths; ths)\n"
        "fun EV l a b c = forget (utilsLib.STEP (datatype_thms, st) (l @ thms) a b c)"))
    write(library / "Holmakefile", include + "\n")
    holmake(library, 1, "lean_stepLib.uo")
    if not heap.exists() or heap.stat().st_mtime < (library / "lean_stepLib.sml").stat().st_mtime:
        run([hol / "bin/buildheap", "--gcthreads=1", "-o", "new.heap", "lean_stepLib.uo"], library)
        (library / "new.heap").rename(heap)
    parts = BUILD / "steps"; written = set(); collected = ""
    write(parts / "Holmakefile", include + " ../steplib\nHOLHEAP = ../steplib/lean.heap\n")
    opening = steps[:first].replace("arm8_stepLib.arm8_step_hex", "lean_stepLib.arm8_step_hex")
    for part in range(PARTS):
        words = [c for c in calls if int(c, 16) % PARTS == part]
        name = "YugoArm8Steps%d" % part
        if not words: continue
        write(parts / (name + "Script.sml"), opening.replace('new_theory "YugoArm8Steps"', 'new_theory "%s"' % name)
              + "".join('val _ = ym_step "%s";\n' % w for w in words) + steps[last:])
        collected += "".join('val _ = save_thm ("ym_step_%s", %sTheory.ym_step_%s);\n' % (w, name, w) for w in words)
        written.add(name + "Script.sml")
    for old in parts.glob("*Script.sml"):
        if old.name not in written: old.unlink()
    write(generated / STEPS, 'open HolKernel boolLib;\nval _ = new_theory "YugoArm8Steps";\n' + collected + steps[last:])
    write(generated / "Holmakefile", include + " ../steps\n")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--yugo", type=pathlib.Path, default=pathlib.Path.home() / "yugolang")
    parser.add_argument("--yugoc", type=pathlib.Path)
    parser.add_argument("--hol", type=pathlib.Path, help="HOL4, if it is not the one in the Yugo checkout")
    half = parser.add_mutually_exclusive_group()
    half.add_argument("--export-only", action="store_true"); half.add_argument("--prove-only", action="store_true")
    parser.add_argument("--fresh", action="store_true")
    parser.add_argument("--jobs", type=int, default=4)
    parser.add_argument("--heap", type=int, default=1800)
    args = parser.parse_args()
    hol = args.hol or args.yugo / "build/proof-backends/HOL"
    yugoc = args.yugoc or args.yugo / "build/win-full/yugoc"
    exported = BUILD / "proof/hol4/generated"; table = BUILD / "proof/rows.txt"
    if args.fresh:
        for path in [p for p in BUILD.glob("*") if not (args.prove_only and p.name == "proof")] + [HERE / "proofs/hol4/.hol"]:
            shutil.rmtree(path, ignore_errors=True)
    if not args.prove_only:
        copy_engine()
        run([yugoc, "proof", "export", "--backend", "hol4"], HERE)
        printed = subprocess.run([yugoc, "run"], cwd=HERE, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, check=True).stdout
        table.write_bytes(printed)
    if args.export_only: return
    generated = BUILD / "generated"; generated.mkdir(exist_ok=True)
    for f in exported.iterdir():
        if f.name != STEPS and f.suffix == ".sml": update(f, generated / f.name)
    # A run that was stopped while it wrote a theory leaves empty files, which Holmake takes for finished.
    for objects in (*BUILD.glob("*/.hol/objs"), HERE / "proofs/hol4/.hol/objs"):
        for empty in [f for f in objects.glob("*Theory.s*") if not f.stat().st_size]:
            for f in objects.glob(empty.stem + ".*"): f.unlink(missing_ok=True)
    def holmake(directory, jobs, *targets):
        # Without a limit, Poly/ML fills the computer's memory before it collects garbage thoroughly.
        run([hol / "bin/Holmake", "--qof", "-j%d" % jobs, *targets], directory,
            env=dict(os.environ, POLY_CLINE_OPTIONS="--maxheap %d" % args.heap))
    prove_steps(hol, exported, generated, holmake)
    rows = BUILD / "rows"; rows.mkdir(exist_ok=True)
    subprocess.run([sys.executable, HERE / "make_rows.py", rows / "new.txt"], input=table.read_bytes(), check=True)
    update(rows / "new.txt", rows / "CabacRowsScript.sml"); (rows / "Holmakefile").write_text("INCLUDES =\n")
    proofs = HERE / "proofs/hol4"
    holmake(proofs, args.jobs)
    loads = sorted({theory for theory, _ in THEOREMS})
    audit = "".join('val _ = load "%sTheory";\n' % t for t in loads) + "open HolKernel;\n" + "".join(
        'val _ = let val th = DB.fetch "%s" "%s"; val (o1,a1) = Tag.dest_tag (Thm.tag th) in '
        'print ("\\n@@%s " ^ String.concatWith "," (o1 @ a1) ^ " hyps " ^ Int.toString (length (Thm.hyp th)) ^ "\\n") end;\n'
        % (theory, t, t) for theory, t in THEOREMS)
    audit += 'val _ = print ("\\n@@AXIOMS " ^ Int.toString (length (List.concat (map (fn t => DB.axioms t handle _ => []) (filter (fn t => String.isPrefix "Cabac" t orelse String.isPrefix "Yugo" t orelse t = "Machine" orelse String.isPrefix "arm8" t) (Lib.U (map (fn t => t :: Theory.ancestry t) [' + ", ".join('"%s"' % t for t in loads) + '])))))) ^ "\\n");\n'
    out = subprocess.run([hol / "bin/hol", "--quiet"], cwd=proofs, input=audit, stdout=subprocess.PIPE, text=True).stdout
    lines = [l[2:] for l in out.splitlines() if l.startswith("@@")]
    expected = ["%s DISK_THM hyps 0" % t for _, t in THEOREMS] + ["AXIOMS 0"]
    if lines != expected: sys.exit("audit failed: %s\n%s" % (lines, out[-1500:]))
    print("proved: " + ", ".join(t for _, t in THEOREMS))

if __name__ == "__main__": main()
