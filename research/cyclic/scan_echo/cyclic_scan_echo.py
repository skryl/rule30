"""Serial generated scans, with a stationary reader for each complete pass."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.cyclic.scan.cyclic_scan import (
    MARKER, VERTICAL, deadline, match, next_tape, pairs, report, seed as plain_seed,
)
from research.cyclic.scan_canal.cyclic_scan_canal import layout, seed as meter_seed
from research.general.orbits.orbits import sample


def tap(n, i):
    return 221*n+14076*i+486


def fresh(n, offset):
    return 221*n+14076*offset+471


def floor_at(n, offset):
    return 221*n+14076*offset+100


def prepare(word, depth, meter):
    if depth < 0:
        raise ValueError("negative scan depth")
    m = len(pairs(word))
    data = "00"*(depth*m)+word
    if meter:
        return meter_seed(data), layout((depth+1)*m).shift-2
    return plain_seed(data), -2


def read_times(t, odd):
    offsets = (1, 6, 7, 8) if odd else (0, 2, 6, 9)
    return tuple(t+d for d in offsets)


def blocks(width, odd):
    """Seven raw cells. The central cell controls occupancy in either phase."""
    if len(width) != 7:
        raise ValueError("expected a seven-cell sample")
    return (width[:4] if odd else width[3:]) if width[3] == "1" else ""


@dataclass(frozen=True)
class Reading:
    site: int
    write: int
    cutoff: int
    tape: str
    dates: tuple
    read: str


@dataclass(frozen=True)
class Result:
    backend: str
    readings: tuple
    printed: str
    edit: tuple | None
    report: int | None
    end: int


def replay(word, depth=1, *, meter=False, delete=False, backend="auto"):
    """The default run is free. Optionally flip one generated letter after sampling it.

    All geometric requests are length-only. The intervention requires the
    last pair to have a live high. On this invalid packet only later reads
    are asserted, with no promise about its low slot or the final receiver.
    """
    p = pairs(word)
    if delete and (not p or p[-1][0] != "1" or depth < 1):
        raise ValueError("deletion requires a live final high and a later scan")
    m, d = len(p), depth*len(p)
    n, odd = m+d, len(word) % 2
    row, h = prepare(word, depth, meter)
    start = h-14076*d
    edit = (tap(n, m-1), start) if delete else None
    end = (layout(n).release+73) if meter else deadline(n)+10
    checks = []
    for i in range(m):
        t = tap(n, i)
        j = start-t+27
        for u in (0, 27):
            checks.extend(((u, j, 4), (u, j-935, 3)))
        checks.extend(((t, start, 4), (t+1, start, 1), (t+2, start-1, 7),
                       (t+935, start, 3), (t+940, start, 1)))
    for s in range(1, depth+1):
        head, f = start+14076*s*m+2, fresh(n, s*m)
        for i in range(m):
            t = tap(n, s*m+i)+2
            checks.extend(((f, head-t+f-3, 7), (t, head-3, 7)))
            checks.extend((u, head, 1) for u in read_times(t, odd))

    origin, span = (-26, 1) if meter else (-13, 14)
    keys = sorted(set(checks)|{(u, origin, span) for u in range(end+1)})
    engine, views = sample(row, keys, backend, flip=edit)
    seen = {}
    clock, matches = [], []
    for key, text in zip(keys, views):
        u, i, width = key
        if (i, width) == (origin, span):
            clock.append(text[0])
            if not meter and text[1:] == MARKER:
                matches.append(u)
        else:
            seen[key] = text
    match(len(clock), end+1, "all detector ticks")
    marker = "00" if meter else VERTICAL
    first = "".join(clock).find(marker)
    first = None if first < 0 else first+(len(marker)-1 if meter else 0)

    # Only after the full replay do we run the independent tag transition.
    phase, pending = next_tape(word)
    match(phase, odd, "phase")
    tape, reads, printed, dates = "", "", "", []
    for i, (a, b) in enumerate(p):
        t = tap(n, i)
        j = start-t+27
        match((seen[0, j, 4], seen[0, j-935, 3]), ("0110", "010"), "old sites")
        high, low = seen[27, j, 4], seen[27, j-935, 3]
        match((high, low), (a+"10"+a, "00"+b), "written slots")
        tape += (high[:2] if high[0] == "1" else "")+(low[:2] if low[-1] == "1" else "")
        match(seen[t, start, 4], high, "high arrival")
        if high[0] == "1":
            dates.extend((t, t+1))
            reads += high[0]+seen[t+1, start, 1]
            match(seen[t+1, start, 1], "1", "second high")
        printed += blocks(seen[t+2, start-1, 7], odd)
        if not (delete and i == m-1):
            match(seen[t+935, start, 3], low, "low arrival")
        if seen[t+935, start, 3][2] == "1":
            dates.extend((t+935, t+940))
            reads += seen[t+935, start, 3][0]+seen[t+940, start, 1]
    match(tape, pending, "first generated tape")
    if not delete:
        match(reads, tape, "first generated scan")
    scans = [Reading(start, 27, floor_at(n, m), tape, tuple(dates), reads)]
    phase, pending = next_tape(pending, phase)
    if delete:
        pending = pending[:-4]
    match(printed, pending, "two-tick outputs")
    stopped = not pending
    for s in range(1, depth+1):
        head, f = start+14076*s*m+2, fresh(n, s*m)
        dates, tape, reads = [], "", ""
        for i in range(m):
            t = tap(n, s*m+i)+2
            stored = blocks(seen[f, head-t+f-3, 7], odd)
            tape += stored
            match(blocks(seen[t, head-3, 7], odd), stored, "later slot")
            if stored:
                for u in read_times(t, odd):
                    dates.append(u)
                    reads += seen[u, head, 1]
        match(tape, pending, ("full storage", s))
        match(reads, tape, ("later stationary scan", s))
        scans.append(Reading(head, f, floor_at(n, (s+1)*m), tape, tuple(dates), reads))
        phase, pending = next_tape(pending, phase)
    for s, c in enumerate(scans):
        match(c.dates, tuple(sorted(set(c.dates))), "strict ordering")
        if not all(c.write < u < c.cutoff for u in c.dates):
            raise AssertionError("scan outside its interval")
        if s:
            match(scans[s-1].cutoff+371, c.write, "gap between scans")
    if depth:
        match(scans[-1].site, h+2, "last stationary head")
    if not delete:
        match(first, ((end if meter else report(n)+42) if stopped else None),
              "first detector date")
        if not meter:
            match(matches[0] if matches else None, report(n) if stopped else None,
                  "first spatial match")
    return Result(engine, tuple(scans), printed, edit, first, end)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("word", nargs="?", default="011")
    p.add_argument("--depth", type=int, default=2)
    p.add_argument("--meter", action="store_true")
    p.add_argument("--delete", action="store_true")
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    z = replay(args.word, args.depth, meter=args.meter, delete=args.delete, backend=args.backend)
    print(f"{z.backend} through tick {z.end}, diagnostic edit {z.edit}")
    for i, c in enumerate(z.readings):
        print(f"Scan {i}    site {c.site}    tick {c.write} stores {c.tape!r}")
        print(f"  Reads {c.read!r} on {c.dates}")
    print(f"Two-tick outputs {z.printed!r}")
    event = "00 ending at −26" if args.meter else "0001000 starting at −13"
    print(f"First {event} through tick {z.end} at {z.report}")


if __name__ == "__main__":
    main()
