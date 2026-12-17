"""Two-cell westbound observations on the Rule 30 orbit used by Pointer.

The controller consumes completed scans in launch order. Scans may arrive
out of order. The verifier below checks gate sites independently.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row
from research.track.needle.track_needle import edge, prepare
from research.track.pointer.track_pointer import Reader


class Passage(NamedTuple):
    depth: int
    available: int


class Trace(NamedTuple):
    backend: str
    tip: int
    rows: list
    scans: list


def sweep(rows, until):
    """One scan per tick. At a single tick all inspected pairs are disjoint.

    Each row starts at the eastern tip and runs westward.
    """
    pending = []
    ready = {}
    out = []
    for t, row in enumerate(rows):
        if t <= until:
            pending.append(t)
        following = []
        for a in pending:
            d = 2*(t-a)
            if d+1 >= len(row):
                return None
            if row[d] == "0":
                ready[a] = d
            elif row[d+1] == "0":
                ready[a] = d+1
            else:
                following.append(a)
        pending = following
        while len(out) in ready:
            out.append(Passage(ready.pop(len(out)), t))
        if len(out) == until+1:
            return out
    return None


def observe(row, until, backend="auto", width=64):
    if width < 2 or until < 0:
        raise ValueError("expected width >= 2 and a nonnegative horizon")
    tip = row.start+len(row.data)-1
    while True:
        windows = [(t, tip+t+1-width, width) for t in range(until+1+width//2)]
        engine, data = sample(row, windows, backend)
        rows = [line[::-1] for line in data]
        scans = sweep(rows, until)
        if scans is not None:
            return Trace(engine, tip, rows, scans)
        width *= 2


class Check(NamedTuple):
    start: int
    depth: int
    bit: int
    flight: int
    output: int


def contact(trace, start, depth, bit):
    """Verify both input paths and the two-cell sample on the same run."""
    rows = trace.rows
    flight = (depth-1)//2
    lane = depth-2*flight
    assert flight > 0 and lane in (1, 2)
    west, east = 1-bit, int(lane == 1)
    assert int(rows[start+depth//2][depth]) == bit
    cone = rows[start][lane:depth+1][::-1]
    assert cone == str(west)+"0"*(2*flight-1)+str(east)
    for d in range(flight):
        r = rows[start+d]
        assert int(r[depth]) == west and int(r[lane+2*d]) == east
    assert rows[start+flight-1][depth-2:depth+1][::-1] == f"{west}0{east}"
    observed = int(rows[start+flight][depth])
    assert observed == west ^ east
    # Diagnostics only. The streaming controller sees no edited data.
    for a in (0, 1):
        for b in (0, 1):
            patch = Row(str(a)+cone[1:-1]+str(b), -flight)
            assert list(patch.cone(0, 0, flight))[-1] == (a ^ b,)
    return Check(start, depth, bit, flight, observed)


class Report(NamedTuple):
    backend: str
    largest: int
    pairs: list
    completed: list
    halt: int | None
    available: int | None


def replay(tape, rules, until, backend="auto"):
    trace = observe(prepare(tape, backend), until, backend)
    reader = Reader(rules)
    pairs, completed = [], []
    halt = available = None
    for t, scan in enumerate(trace.scans):
        position = trace.tip-scan.depth
        assert position == edge(trace.rows[t][::-1], trace.tip+1-len(trace.rows[t]))
        event = reader.feed(position)
        if event.head is not None:
            k = len(pairs)
            first = t-(2 << (3*k))
            depth = min(trace.scans[first].depth, scan.depth)
            assert int(tape[0]) == event.head
            pairs.append((contact(trace, first, depth, event.head),
                          contact(trace, t, depth, 1-event.head)))
            tape = tape[1:]+(rules[k % len(rules)] if event.head else "")
        if event.completed:
            assert event.halt == (not tape)
            completed.append(t)
        if event.halt:
            halt, available = t, scan.available
            break
    return Report(trace.backend, max(s.depth for s in trace.scans), pairs,
                  completed, halt, available)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto" if EXE.is_file() else "python")
    parser.add_argument("--until", type=int, default=33000)
    args = parser.parse_args()
    for word in ("01", "11"):
        print(word, replay(word, ("0", "10"), args.until, args.backend))
