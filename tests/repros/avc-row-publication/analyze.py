"""Account for each slow reference read on the timeline of its own producer."""
import argparse
from bisect import bisect_left, bisect_right
from collections import Counter, defaultdict
from itertools import pairwise
import json
import math
from pathlib import Path
from statistics import median
import struct
from typing import NamedTuple

PRODUCER, ADVANCE, COPY, RELEASE, WAIT, ODD_ROW, FINISH = range(1, 8)
BATCH, JOB, SERIAL, ROW_WAIT, BUDGET_STOP, PLAN = range(8, 14)
COMPACT_BYTES, QUEUE_WAIT, REFERENCE_SPARE = 14, 15, 16
RECORD = struct.Struct("=QQqqqqq")


class Event(NamedTuple):
    begin: int
    end: int
    kind: int
    gate: int
    value: int
    extra: int
    actor: int


def keyed(events):
    result = {event.value: event for event in events}
    assert len(result) == len(events)
    return result


def percentile(values, q):
    return sorted(values)[math.ceil(q * len(values)) - 1]


def analyze_gate(events, upstream, times, stages, counts):
    start, = events[PRODUCER]
    height = start.value
    advances = keyed(events[ADVANCE])
    copies = keyed(events[COPY])
    releases = keyed(events[RELEASE])
    finishes = keyed(events[FINISH])
    row_done = {y: e.begin for y, e in keyed(events[ODD_ROW]).items()}
    assert copies.keys() == releases.keys() and advances.keys() == finishes.keys()
    assert all(e.actor == start.gate for kind, rows in events.items() if kind != WAIT for e in rows)

    phases = [(0, "before producer start"), (start.begin, "reconstruction")]
    released_y = sorted(releases)
    publishing_advance = {}
    previous_y = 0
    for y in sorted(advances):
        a = advances[y]
        row_done.setdefault(y, a.begin)
        phases.append((a.begin, "deblocking"))
        times["filter per advance"].append(a.end - a.begin)
        if a.extra > previous_y:
            c, release = copies[a.extra], releases[a.extra]
            assert c.extra == previous_y and previous_y < a.extra <= y
            assert a.begin <= a.end <= c.begin <= c.end <= release.begin <= release.end <= finishes[y].begin
            phases.extend([(a.end, "motion history and setup"), (c.begin, "pixel copy"),
                           (c.end, "release setup"), (release.begin, "publication bookkeeping")])
            times["history per publication"].append(c.begin - a.end)
            times["copy per publication"].append(c.end - c.begin)
            times["release to notify return"].append(release.end - release.begin)
            for row in range(previous_y + 16, a.extra + 1, 16):
                assert row_done[row] <= release.begin
                times["reconstructed row to release"].append(release.begin - row_done[row])
            publishing_advance[a.extra] = a
            previous_y = a.extra
        else:
            phases.append((a.end, "publication bookkeeping"))
        phases.append((finishes[y].begin, "reconstruction"))
    assert previous_y == height and sorted(row_done) == list(range(16, height + 1, 16))
    assert list(row_done[y] for y in sorted(row_done)) == sorted(row_done.values())
    assert all(a[0] <= b[0] for a, b in pairwise(phases))

    phase_starts = [t for t, _ in phases]
    for wait in upstream:
        i = bisect_right(phase_starts, wait.begin) - 1
        assert phases[i][1] == "reconstruction" and wait.end <= phase_starts[i + 1]
    for wait in upstream:
        phases.extend([(wait.begin, "producer waiting for its reference"), (wait.end, "reconstruction")])
    phases.sort(key=lambda p: p[0])
    phase_starts = [t for t, _ in phases]
    counts["producers"] += 1
    counts["reconstructed rows"] += len(row_done)
    counts["publications"] += len(releases)
    for wait in events[WAIT]:
        index = bisect_left(released_y, wait.value)
        watermark = released_y[index]
        assert watermark <= wait.extra and wait.value > 0
        release = releases[watermark]
        assert release.begin <= wait.end
        # A release can race the timestamp just after the initial acquire load.
        stop = max(release.begin, wait.begin)
        counts["slow reads"] += 1
        counts["already released at start"] += release.begin <= wait.begin
        counts["later watermark on return"] += watermark < wait.extra
        total = wait.end - wait.begin
        times["slow read"].append(total)
        times["release to resume"].append(wait.end - stop)
        stages["release to resume"] += wait.end - stop
        requested_y = ((wait.value + 15) // 16) * 16
        row_finished = row_done[requested_y]
        # Under the filtered decoder's two-row lookahead, this is the part
        # spent waiting for the *extra* reconstruction row of a two-row batch.
        # Unfiltered gates can release earlier and contribute zero here.
        lookahead_done = row_done[min(height, requested_y + 32)]
        ready_advance = publishing_advance[watermark]
        extra = max(0, min(stop, ready_advance.begin) - max(wait.begin, lookahead_done))
        times["cadence after two more rows"].append(extra)
        times["wait before requested row done"].append(max(0, min(stop, row_finished) - wait.begin))
        times["wait after row done before release"].append(max(0, stop - max(row_finished, wait.begin)))
        t = wait.begin
        i = bisect_right(phase_starts, t) - 1
        while t < stop:
            until = min(stop, phase_starts[i + 1])
            stages[phases[i][1]] += until - t
            t = until
            i += 1


def worker_summary(schedule, slow_reads, elapsed, frames):
    batches = sorted(schedule[BATCH])
    jobs = sorted(schedule[JOB])
    if (not batches or max(b.value for b in batches) != 4 or any(b.value < 2 for b in batches)
            or any(j.extra != 1 for j in jobs)
            or len(jobs) + len(schedule[SERIAL]) != frames):
        raise ValueError("worker accounting requires four lanes and single-slice jobs in traced dispatches")
    assert all(a.end <= b.begin for a, b in pairwise(batches))
    starts = [b.begin for b in batches]
    by_batch = defaultdict(list)
    by_worker = defaultdict(list)
    for job in jobs:
        i = bisect_right(starts, job.begin) - 1
        if i < 0 or job.end > batches[i].end:
            raise ValueError("found a picture job outside a traced dispatch")
        by_batch[i].append(job)
        by_worker[job.gate].append(job)
    waits = schedule[ROW_WAIT]
    assert Counter((w.begin, w.end) for w in waits) == slow_reads
    worker_starts = {worker: [j.begin for j in spans] for worker, spans in by_worker.items()}
    wait_by_lane = Counter()
    for spans in by_worker.values():
        assert all(a.end <= b.begin for a, b in pairwise(spans))
    for w in waits:
        i = bisect_right(worker_starts[w.gate], w.begin) - 1
        assert i >= 0 and w.end <= by_worker[w.gate][i].end and w.extra in (0, 1)
        wait_by_lane[bisect_right(starts, w.begin) - 1, w.gate] += w.end - w.begin

    def wall(events):
        return sum(e.end - e.begin for e in events)

    grouped = wall(batches)
    assert 0 < grouped <= elapsed
    capacity = 4 * grouped
    drain = vacant = last_lane_wait = solo = 0
    sizes = Counter()
    for i, batch in enumerate(batches):
        assigned = by_batch[i]
        last = {}
        for job in assigned:
            last[job.gate] = job.end
        assert 0 < len(last) <= batch.value and len(assigned) == batch.extra
        sizes[batch.extra] += 1
        vacant += (4 - len(last)) * (batch.end - batch.begin)
        # A lane may claim another picture. Only its final completion starts its idle tail.
        ends = sorted((end, lane) for lane, end in last.items())
        last_end, last_lane = ends[-1]
        drain += sum(last_end - end for end in last.values())
        solo += last_end - (ends[-2][0] if len(ends) > 1 else assigned[0].begin)
        last_lane_wait += wait_by_lane[i, last_lane]
    job_wall = wall(jobs)
    wait_wall = wall(waits)
    job_cpu = sum(j.value for j in jobs)
    cpu_outside_wait = job_cpu - sum(w.value for w in waits)
    parts = {"on CPU outside row waits": cpu_outside_wait, "row waits": wait_wall,
             "off CPU inside jobs outside row waits": job_wall - wait_wall - cpu_outside_wait,
             "finished workers waiting for last job": drain, "unassigned lanes": vacant,
             "dispatch, join and gaps between jobs": capacity - vacant - drain - job_wall}
    assert sum(parts.values()) == capacity and min(parts.values()) >= 0
    result = {"dispatch % of decode": 100 * grouped / elapsed, "worker CPU cores during dispatch": job_cpu / grouped,
              "serial pictures": len(schedule[SERIAL]), "serial % of decode": 100 * wall(schedule[SERIAL]) / elapsed,
              "planning % of decode": 100 * wall(schedule[PLAN]) / elapsed, "budget stops": len(schedule[BUDGET_STOP]),
              "last lane row waits % of dispatch": 100 * last_lane_wait / grouped,
              "only last lane unfinished % of dispatch": 100 * solo / grouped}
    for name, ns in parts.items():
        result[name + " % of four lanes"] = 100 * ns / capacity
    for size, count in sizes.items():
        result[f"batches of {size} pictures"] = count
    if schedule[COMPACT_BYTES]:
        admitted = [e.value for e in schedule[COMPACT_BYTES] if e.extra]
        assert all(size <= 128 * 1024**2 for size in admitted)
        rings = [b for b in batches if b.gate]
        result["rolling dispatches"] = len(rings)
        result["pictures in rolling dispatches"] = sum(b.extra for b in rings)
        result["largest admitted workspace MiB"] = max(admitted, default=0) / 1024**2
        result["compact admissions over budget"] = sum(not e.extra for e in schedule[COMPACT_BYTES])
        if schedule[REFERENCE_SPARE]:
            retained = [e.value for e in schedule[REFERENCE_SPARE] if e.extra == 0]
            assert retained and max(retained) <= 128 * 1024**2
            result["published reference spares retained"] = len(retained)
            result["published reference spares reused"] = sum(e.extra == 1 for e in schedule[REFERENCE_SPARE])
            result["largest workspace at spare retention MiB"] = max(retained) / 1024**2
        if QUEUE_WAIT in schedule:
            for wait in schedule[QUEUE_WAIT]:
                i = bisect_right(starts, wait.begin) - 1
                assert i >= 0 and batches[i].gate and wait.end <= batches[i].end and wait.value in (0, 1, 2)
            for reason, label in [(1, "empty queue"), (2, "no free reconstruction plane")]:
                resumed = [e for e in schedule[QUEUE_WAIT] if e.value == reason]
                result[label + " to next job % of four lanes"] = 100 * wall(resumed) / capacity
    for flag, name in enumerate(("pixel", "colocated motion")):
        reads = [w for w in waits if w.extra == flag]
        result[name + " slow reads"] = len(reads)
        result[name + " wait ms/frame"] = wall(reads) / (1e6 * frames)
    return result


def report(path, elapsed=None, frames=None):
    groups = defaultdict(lambda: defaultdict(list))
    upstream = defaultdict(list)
    schedule = defaultdict(list)
    for record in RECORD.iter_unpack(path.read_bytes()):
        event = Event(*record)
        assert event.end >= event.begin
        if BATCH <= event.kind <= REFERENCE_SPARE:
            schedule[event.kind].append(event)
            continue
        assert event.gate > 0 and PRODUCER <= event.kind <= FINISH
        groups[event.gate][event.kind].append(event)
        if event.kind == WAIT and event.actor:
            assert event.actor != event.gate
            upstream[event.actor].append(event)
    stages, counts, times = Counter(), Counter(), defaultdict(list)
    for gate, events in groups.items():
        analyze_gate(events, upstream[gate], times, stages, counts)
    total = sum(times["slow read"])
    assert sum(stages.values()) == total
    assert sum(sum(times[k]) for k in ["wait before requested row done", "wait after row done before release",
                                       "release to resume"]) == total
    row = {name: counts[name] for name in ("producers", "publications", "reconstructed rows",
                                           "slow reads", "already released at start", "later watermark on return")}
    row["total reader ms"] = total / 1e6
    for name, ns in stages.items():
        if total:
            row[name + " %"] = 100 * ns / total
    for name, samples in times.items():
        if not samples:
            continue
        row[name + " p50 us"] = median(samples) / 1000
        row[name + " p95 us"] = percentile(samples, .95) / 1000
        if total and (name.startswith("wait ") or name == "cadence after two more rows"):
            row[name + " %"] = 100 * sum(samples) / total
    if schedule:
        if not elapsed or not frames:
            raise ValueError("worker accounting needs elapsed decode time and picture count")
        slow_reads = Counter((w.begin, w.end) for events in groups.values() for w in events[WAIT])
        row.update(worker_summary(schedule, slow_reads, elapsed, frames))
    return row


def report_waits(path):
    gates = defaultdict(lambda: defaultdict(list))
    for record in RECORD.iter_unpack(path.read_bytes()):
        event = Event(*record)
        assert event.gate > 0 and event.kind in (RELEASE, WAIT) and event.end >= event.begin
        gates[event.gate][event.kind].append(event)
    waits, resumes = [], []
    publications = 0
    early_count = covered_count = 0
    for events in gates.values():
        releases = keyed(events[RELEASE])
        watermarks = sorted(releases)
        assert watermarks and watermarks[0] > 0
        publications += len(watermarks)
        early = {mark for mark in watermarks[:-1] if (mark // 16) % 2 == 1}
        covered = set()
        for wait in events[WAIT]:
            mark = watermarks[bisect_left(watermarks, wait.value)]
            released = releases[mark].begin
            assert 0 < wait.value <= mark <= wait.extra and released <= wait.end
            waits.append(wait.end - wait.begin)
            resumes.append(wait.end - max(released, wait.begin))
            if mark in early and wait.begin <= released:
                covered.add(mark)
        early_count += len(early)
        covered_count += len(covered)
    row = {"publications": publications, "early publications": early_count,
           "early publications with observed reader": covered_count,
           "slow reads": len(waits), "total reader ms": sum(waits) / 1e6}
    for name, samples in [("slow read", waits), ("release to resume", resumes)]:
        if samples:
            row[name + " p50 us"] = median(samples) / 1000
            row[name + " p95 us"] = percentile(samples, .95) / 1000
    return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory containing timing.json and event files")
    parser.add_argument("reader", nargs="?", default="trace", choices=["trace", "1", "2", "fixed", "demand", "batch", "compact", "reuse"])
    args = parser.parse_args()
    directory = args.directory
    timing = json.loads((directory / "timing.json").read_text())
    runs = timing["runs"]
    capture = []
    for r in runs:
        if r["name"] != args.reader:
            continue
        path = directory / f'{r["round"]}-{r["run"]}.bin'
        if args.reader in ("fixed", "demand"):
            capture.append(report_waits(path))
        else:
            capture.append(report(path, r["ns"], timing["frames"]))
    if not capture:
        parser.error(f"no runs for {args.reader!r} in {directory}")
    result = {key: median(row.get(key, 0) for row in capture) for key in sorted(set().union(*capture))}
    result["reader ms/frame"] = result["total reader ms"] / timing["frames"]
    for name in sorted({r["name"] for r in runs}):
        per_round = defaultdict(list)
        for r in runs:
            if r["name"] == name:
                per_round[r["round"]].append(r["ns"])
        result[name + " fps"] = timing["frames"] * 1e9 / median(sum(v) / len(v) for v in per_round.values())
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
