"""Simultaneous raw payload contacts and an exact pending-queue rewrite.

The unedited experiment reads the physical vector at one common tick.
The optional copy and single-cell perturbations are diagnostic runs.
"""

import argparse
from typing import NamedTuple

from research.compass_growth.counter_race_pair_tag_shift_echo.compass_growth_counter_race_pair_tag_shift_echo import (
    Layout, PROGRAM, encode, measure, observe, replay, smallest,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary


def tick(layout):
    return layout.delay+22*(len(layout.payload)-1)+13


def contacts(layout):
    y = layout.ports[2]
    return tuple(y+22*j+12 for j in reversed(range(len(layout.payload))))


def slots(layout, marked):
    return tuple(12*(layout.c-len(layout.payload)+j)+4+int(marked)
                 for j in range(len(layout.payload)))


def command(layout):
    return 6*(2*layout.c+2*len(layout.payload)-1)


def sheet(layout, marked, backend="auto"):
    """The live strip, in spatial order, read in a single row."""
    m = tick(layout)
    y = layout.ports[2]
    _, (data,) = sample(encode(layout, marked), [(m, y+11, 22*(len(layout.payload)-1)+3)], backend)
    return data


def vector(layout, marked, backend="auto"):
    return sheet(layout, marked, backend)[1::22][::-1]


def assign(n, target, marked=False, *, backend="auto"):
    """Solve for a logical payload producing a requested raw vector."""
    layout = Layout(n, binary(target))
    trial = ["0"]*len(target)
    for j, wanted in enumerate(target):
        current = Layout(n, "".join(trial))
        if vector(current, marked, backend)[j] != wanted:
            trial[j] = "1"
    logical = "".join(trial)
    if vector(Layout(layout.n, logical), marked, backend) != target:
        raise AssertionError("triangular inversion failed")
    return logical


def pending(layout, marked):
    expected = command(layout)
    for i, (pc, q) in enumerate(PROGRAM.states(layout.word(marked), expected)):
        pass
    if i != expected or pc != expected % 12 or "".join(q[k] for k in slots(layout, marked)) != layout.payload:
        raise AssertionError("incorrect pending items")
    return q


def intervention(layout, marked, j, backend="auto"):
    """One cell, monitored through the matching return."""
    if not 0 <= j < len(layout.payload):
        raise ValueError("bad contact index")
    flip = (tick(layout), contacts(layout)[j])
    times = layout.times(j)
    clean = measure(layout, marked, times[-1], backend)
    changed = measure(layout, marked, times[-1], backend, flip)
    before, after = tuple(observe(clean)), tuple(observe(changed))
    if clean[-1][:times[-1]] != changed[-1][:times[-1]] or clean[-1][-1] == changed[-1][-1]:
        raise AssertionError("wrong first raw change at Z")
    if any(before[t] != after[t] for t in times[:2]):
        raise AssertionError("a prior selection changed")
    if any(before[layout.times(i)[2]] != after[layout.times(i)[2]] for i in range(j)):
        raise AssertionError("an earlier V report changed")
    if before[-1] == after[-1]:
        raise AssertionError("missing target change")
    return flip, times[-1], before[-1], after[-1]


class Rewrite(NamedTuple):
    tick: int
    changed_sites: tuple
    changed_slots: tuple
    reports: tuple
    alarms: tuple


def swap(n, original, donor, marked=False, *, laps=12, backend="auto"):
    """One common-row substitution followed by untouched Rule 30 evolution."""
    if len(original) != len(donor):
        raise ValueError("the two messages must have the same width")
    a, b = Layout(n, original), Layout(n, donor)
    ta = replay(n, original, marked, laps=laps, backend=backend)
    tb = replay(n, donor, marked, laps=laps, backend=backend)
    m = tick(a)
    left = a.ports[2]+11
    sites = tuple(left+i for i, (x, y) in enumerate(zip(
        sheet(a, marked, backend), sheet(b, marked, backend), strict=True)) if x != y)
    ports = a.ports
    windows = ((t, p, 1) for t in range(len(ta.streams[0])) for p in ports)
    _, data = sample(encode(a, marked), windows, backend, flips=[(m, q) for q in sites])
    streams = tuple("".join(data[i::4]) for i in range(4))
    reports = tuple(observe(streams))
    transition = 11*(command(a)//6)+12
    if reports != ta.reports[:transition]+tb.reports[transition:]:
        raise AssertionError("reports differ outside the prescribed rewrite")
    if streams[0][:len(reports)] != ta.streams[0][:len(reports)]:
        raise AssertionError("clock changed before the final report")
    qa, qb = pending(a, marked), pending(b, marked)
    diff = tuple(i for i, (x, y) in enumerate(zip(qa, qb, strict=True)) if x != y)
    if diff != tuple(s for s, x, y in zip(slots(a, marked), original, donor, strict=True) if x != y):
        raise AssertionError("a different source cell was changed")
    return Rewrite(m, sites, diff, reports, ta.alarms)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("target")
    cli.add_argument("--n", type=int)
    cli.add_argument("--marked", action="store_true")
    cli.add_argument("--donor")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    n = smallest(len(args.target)) if args.n is None else args.n
    logical = assign(n, args.target, args.marked, backend=args.backend)
    layout = Layout(n, logical)
    print("tick", tick(layout), "logical payload", logical, "raw vector", args.target)
    print("sites", contacts(layout), "queue offsets", slots(layout, args.marked))
    for index in range(len(logical)):
        print("flip, tick, before, after", intervention(layout, args.marked, index, args.backend))
    if args.donor is not None:
        result = swap(n, logical, args.donor, args.marked, backend=args.backend)
        print("sites changed", len(result.changed_sites), "queue changes", result.changed_slots)
        print("alarm dates", result.alarms)
