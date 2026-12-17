"""Single-column readout of a three-loop two-counter program under Rule 30."""
import argparse
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.quick.islands.quick_islands import encode
from research.quick.islands_signal.quick_islands_signal import frames, hits
from research.general.rule30.rule30 import Row


class State(NamedTuple):
    pc: str
    x: int
    y: int


# DEC lists nonzero, then zero exit. Only positive tests consume a unit.
PROGRAM = {
    "start": ("decY", "first", "slow"),
    "first": ("incY", "fast"),
    "slow": ("decX", "single", "back"),
    "single": ("incY", "slow"),
    "fast": ("decX", "triple", "back"),
    "triple": ("incY", "pay2"),
    "pay2": ("incY", "pay3"),
    "pay3": ("incY", "fast"),
    "back": ("decY", "restore", "even"),
    "restore": ("incX", "back"),
    "even": ("decX", "odd", "stop"),
    "odd": ("decX", "even", "sink"),
    "sink": ("decX", "sink", "sink"),
    "stop": ("halt",),
}


def step(state):
    pc, x, y = state
    op, *targets = PROGRAM[pc]
    if op == "decY":
        return State(targets[y == 0], x, max(y-1, 0))
    if op == "decX":
        return State(targets[x == 0], max(x-1, 0), y)
    if op == "incY":
        return State(targets[0], x, y+1)
    if op == "incX":
        return State(targets[0], x+1, y)
    return state


def tape(x, y):
    """Unary blocks only. No simulation, parities or event times."""
    if min(x, y) < 0:
        raise ValueError("negative input counter")
    unit = (1, 0)
    delimiter = (0, 0)
    check = (0, 1)
    base = x+max(0, y-1)
    bonus = 2*x+1
    return ([(int(y == 0), 0)] + [unit, unit]*x + [delimiter] +
            [unit, unit]*base + [unit, delimiter, unit]*bonus +
            [delimiter] + [unit]*(base+bonus) + [check])


def seed(x, y) -> Row:
    return encode(tape(x, y), check=True)


class Trace(NamedTuple):
    backend: str
    through: int
    frames: tuple[tuple[int, int], ...]
    alarms: tuple[int, ...]
    column: str
    rows: list[str]


def replay(row, flip=None, *, backend="auto", extra=1):
    """Run one exact cone, optionally inverting site 7 after a silent write."""
    count, rem = divmod(len(row.data)-26, 4290)
    if rem or count < 8 or extra < 0:
        raise ValueError("invalid board length or horizon")
    if flip is not None and not 0 <= flip < count-1:
        raise ValueError("choose a silent slot")
    end = 240*(count+extra)
    edit = None if flip is None else (240*flip+60, 7)
    engine, rows = sample(row, ((t, 0, 10) for t in range(end+1)), backend, flip=edit)
    first = "".join(r[1] for r in rows)
    tests = tuple(frames(first))
    alarms = tuple(hits(r[2] for r in rows))
    spatial = tuple(t for t, r in enumerate(rows) if r[1:6] == "00001")
    assert alarms == spatial == tuple(t-1 for t, b in tests if b)
    assert tuple(t for t, _ in tests) == (240*(count-1)+78,)
    return Trace(engine, end, tests, alarms, first, rows)


def debit_y(rows, t):
    """The three samples for a live Y-zero test."""
    return int(rows[t+11][0]) or (int(rows[t+251][0]) and int(rows[t][7]))


def verify(trace, x, y, edited=False):
    """Check all physical launches against an independent unit-step interpreter.

    Use only on ordinary execution or an edit in the first slot. The
    optional edit replaces one DECY exit with the opposite exit.
    """
    r = trace.rows
    assert r[60][7] == str(int(y == 0))
    slow = (y == 0) ^ edited
    state, t = State("start", x, y), 0
    base, bonus = x+max(0, y-1), 2*x+1
    visits = []
    while True:
        visits.append((t, state))
        pc, u, v = state
        if pc in ("stop", "sink"):
            assert u == v == 0
            assert trace.frames == ((t+67, int(pc == "stop")),)
            assert trace.alarms == ((t+66,) if pc == "stop" else ())
            return tuple(visits)
        if pc == "start" and edited:
            state = State("slow" if slow else "first", u, max(0, v-1))
        else:
            state = step(state)
        if pc == "start":
            dt = 240 if slow else 60
        elif pc in ("slow", "fast"):
            assert r[t][7] == r[t][9] == str(int(pc == "slow"))
            assert int(r[t+11][0]) == (u == 0)
            dt = 240 if not u else 60
        elif pc == "back":
            assert r[t][7] == r[t][9] == str(int(slow))
            assert debit_y(r, t) == (v == 0)
            if v:
                dt = 300
            else:
                dt = 240+(960*bonus if slow else 0)
        elif pc == "restore":
            dt = 180 if u < base else 420
        elif pc in ("even", "odd"):
            assert r[t][7] == r[t][9] == str(int(pc == "odd"))
            assert int(r[t+11][0]) == (u == 0)
            dt = 240 if u else 11
        else:
            dt = {"first": 180, "single": 420, "triple": 100,
                  "pay2": 100, "pay3": 220}[pc]
        t += dt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    args = parser.parse_args()
    row = seed(args.x, args.y)
    print(f"Finite patch {len(row.data)} cells, left period {len(row.left)}, right period 1")
    for edited in (False, True):
        trace = replay(row, 0 if edited else None)
        visits = verify(trace, args.x, args.y, edited)
        label = "Gate inverted" if edited else "Ordinary"
        print(f"{label} at {visits[-1][0]} reached {visits[-1][1].pc}, "
              f"site 1 {trace.frames}, site 2 {trace.alarms}")


if __name__ == "__main__":
    main()
