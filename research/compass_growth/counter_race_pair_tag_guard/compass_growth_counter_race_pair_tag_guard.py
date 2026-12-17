"""An exact simultaneous empty test for PairTag, including both interventions.

The observations come from a single ordinary Rule 30 cone, with zero,
one or two explicit diagnostic flips. The separate checker executes the
tag table only after all raw readings have been recorded.
"""

import argparse
from typing import NamedTuple

from research.compass_growth.counter_race_pair_tag.compass_growth_counter_race_pair_tag import (
    EMPTY, PROGRAM, TAILS, Reading, changed, encode, first_suffix, tape,
)
from research.general.orbits.orbits import sample


class Trace(NamedTuple):
    backend: str
    readings: tuple
    first: int | None
    five: int | None


class Trial(NamedTuple):
    trace: Trace
    edits: tuple
    empty: int | None
    writes: tuple
    through: int


def detect(raw):
    """Fixed sites -1, 2, 3, 4 and 6 to 10 in a raw window starting at -1."""
    return ((raw[7:12] == "11100" and raw[0] == "1") or
            (raw[7:12] == "00111" and raw[5] == "1") or
            raw[3:6] == "101")


def observe(row, through, backend="auto", edits=()):
    name, rows = sample(row, ((t, -1, 13) for t in range(through+1)), backend, flips=edits)
    for t, j in edits:
        rows[t] = changed(rows[t], j+1)  # sample takes the window before applying a flip
    first = five = None
    readings = []
    for t, raw in enumerate(rows):
        if first is None and detect(raw):
            first = t
        if five is None and raw[7:12] in EMPTY:
            five = t
        p = (t-9) % 11
        if t < 9 or p > 2:
            continue
        cells = raw[7:]
        head = cells[2]
        if p == 1:
            head = str(1-int(cells[3] if cells[4] == "1" else cells[2]))
        readings.append(Reading(t, p, head, cells))
    return Trace(name, tuple(readings), first, five)


def check(word, trace, edits):
    q = word
    writes = []
    for i, (t, p, value, cells) in enumerate(trace.readings):
        if (t, 10) in edits or (t, 11) in edits:
            if q != "1" or p != 0 or cells[2] != "1" or "1" not in cells[4:]:
                raise AssertionError(("insertion", i, q, cells))
            q = "11"
        if (t, 9) in edits:
            if q != "11" or p != 1 or cells[2:5] != "010":
                raise AssertionError(("pending", i, q, cells))
            q = "10"
        if not q:
            return t, tuple(writes)
        if i % 3 != p or value != q[0]:
            raise AssertionError(("head", t, p, q, value))
        if p == 1 and len(q) <= 2:
            if q[-1] == cells[3] or (len(q) == 2) != (cells[4] == "0"):
                raise AssertionError(("written item", t, q, cells))
        extra = PROGRAM.rules[p] if value == "1" else ""
        if extra:
            writes.append((t, extra))
        q = q[1:]+extra
    return None, tuple(writes)


def replay(n, tail, laps=3, backend="auto", *, insert=None, erase=None):
    word = tape(n, tail)
    if laps < 1:
        raise ValueError("expected at least one lap")
    edits = []
    t = first_suffix(n)
    if insert is not None:
        if tail != "1" or insert not in (10, 11):
            raise ValueError("raise site 10 or 11 on the singleton")
        edits.append((t, insert))
    if erase is not None:
        if erase < 0 or (tail != "11" and insert is None):
            raise ValueError("erase a generated item on a live lap")
        edits.append((t+11*erase+1, 9))
    edits = tuple(edits)
    through = t+11*max(laps, (erase or 0)+1)+32
    trace = observe(encode(word), through, backend, edits)
    empty, writes = check(word, trace, edits)
    if erase is not None:
        expected = edits[-1][0]+10
    elif insert is not None or tail == "11":
        expected = None
    else:
        expected = t+(1 if tail == "0" else 2)
    if empty != trace.first or empty != expected:
        raise AssertionError(("detector", empty, trace.first, expected))
    return Trial(trace, edits, empty, writes, through)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("tail", choices=TAILS)
    parser.add_argument("--laps", type=int, default=3)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--insert", type=int, choices=(10, 11))
    parser.add_argument("--erase", type=int)
    args = parser.parse_args()
    trial = replay(args.n, args.tail, args.laps, args.backend, insert=args.insert, erase=args.erase)
    print("edits", trial.edits, "through", trial.through)
    print("writes", len(trial.writes), "first", trial.writes[:8])
    print("empty", trial.empty, "guard", trial.trace.first, "five sites", trial.trace.five)
