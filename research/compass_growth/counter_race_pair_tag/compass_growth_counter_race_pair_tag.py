"""A stationary cyclic tag rewrite including a write on a terminating orbit.

The physical experiment receives only the initial row, a finite horizon,
and an optional diagnostic edit. It records all ticks. A separate source
interpreter checks the queue and head readings after the experiment.
"""

import argparse
from functools import lru_cache
from typing import NamedTuple

from research.compass_growth.counter_race_cancel.compass_growth_counter_race_cancel import encode as race, start
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program, Row


PROGRAM = Program(("1", "", "11"))
TAILS = ("0", "1", "11")
EMPTY = ("11100", "00111")


def tape(n, tail):
    if n < 0 or tail not in TAILS:
        raise ValueError("choose n >= 0 and tail 0, 1, or 11")
    return "010"*(26*(n+1))+tail


def parse(word):
    n = len(word)//78-1
    tail = word[78*(n+1):]
    if n < 0 or tail not in TAILS or tape(n, tail) != word:
        raise ValueError("expected (010)^(26(n+1)) followed by 0, 1, or 11")
    return n, tail


def wire(n):
    return 14+143*(n+1)


def first_suffix(n):
    return 286*(n+1)+9


def changed(data, k):
    return data[:k]+str(1-int(data[k]))+data[k+1:]


@lru_cache(maxsize=16)
def encode(word):
    """Same coordinates, width and exteriors on all three suffixes."""
    n, tail = parse(word)
    base = race(n+1, n) if tail == "0" else race(n, n+1)
    lo, end = start(n+1), 16+143*(n+2)
    data = cone(base, lo, end)
    if tail == "11":
        if data[wire(n)-lo] != "0":
            raise AssertionError("switch already high")
        data = changed(data, wire(n)-lo)
    return Row(data, lo, base.left, base.right)


class Reading(NamedTuple):
    tick: int
    phase: int
    head: str
    cells: str  # 6 through 11, west to east


class Observation(NamedTuple):
    backend: str
    readings: tuple
    vacancy: int | None
    column: int | None
    alarm: int | None


class Trial(NamedTuple):
    physical: Observation
    empty: int | None
    writes: tuple
    edit: tuple | None
    through: int


def observe(row, through, backend="auto", edit=None):
    """Fixed sites, no input length, source word, or expected verdict."""
    name, rows = sample(row, ((t, -2, 14) for t in range(through+1)), backend, flip=edit)
    if edit is not None:
        t, j = edit
        rows[t] = changed(rows[t], j+2)  # sample applies the edit after its read
    vacancy = column = alarm = None
    readings = []
    for t, raw in enumerate(rows):
        cells = raw[8:]
        if vacancy is None and cells[:5] in EMPTY:
            vacancy = t
        if column is None and t >= 2 and rows[t-2][6]+rows[t-1][6]+raw[6] == "111":
            column = t
        if alarm is None and raw[:4] == "0011":
            alarm = t
        p = (t-9) % 11
        if t < 9 or p > 2:
            continue
        head = cells[2]
        if p == 1:
            head = str(1-int(cells[3] if cells[4] == "1" else cells[2]))
        readings.append(Reading(t, p, head, cells))
    return Observation(name, tuple(readings), vacancy, column, alarm)


def check(word, out, edit):
    """Compare the fixed-phase reads with the ordinary cyclic tag table."""
    q = word
    writes = []
    for i, (t, p, value, cells) in enumerate(out.readings):
        if edit in ((t, 10), (t, 11)):
            if q != "1" or p:
                raise AssertionError("wrong singleton for insertion")
            q = "11"
        if edit == (t, 9):
            if q != "11" or p != 1:
                raise AssertionError("missing pending item")
            q = "10"
        if not q:
            return t, tuple(writes)
        if i % 3 != p or value != q[0]:
            raise AssertionError(("wrong head", t, p, value, q))
        if p == 0 and value == "1":
            if cells[1:4] != "111" or ("1" in cells[4:]) != (len(q) == 2):
                raise AssertionError(("load", t, cells, q))
        if p == 1 and len(q) <= 2:
            older = cells[4] == "0"
            pending = str(1-int(cells[3]))
            if len(q) != 1+older or pending != q[-1] or (older and cells[2] != "0"):
                raise AssertionError(("write", t, cells, q))
        add = PROGRAM.rules[p] if value == "1" else ""
        if add:
            writes.append((t, add))
        q = q[1:]+add
    return None, tuple(writes)


def replay(n, tail, laps=3, backend="auto", *, erase=None, insert=None):
    word = tape(n, tail)
    if laps < 1 or (erase is not None and (tail != "11" or erase < 0)):
        raise ValueError("choose laps >= 1 and erase only on 11 at a nonnegative lap")
    if insert is not None and (tail != "1" or insert not in (10, 11)):
        raise ValueError("insert only on 1 using site 10 or 11")
    t = first_suffix(n)
    edit = None
    if erase is not None:
        edit = (t+11*erase+1, 9)
    elif insert is not None:
        edit = (t, insert)
    through = t+11*max(laps, (erase or 0)+1)+32
    out = observe(encode(word), through, backend, edit)
    empty, writes = check(word, out, edit)
    if erase is not None:
        expected = edit[0]+10, edit[0]+12, edit[0]+16
    elif insert is not None or tail == "11":
        expected = None, None, None
    elif tail == "1":
        expected = t+2, t+24, t+28
    else:
        expected = t+1, t+13, t+17
    if (empty, out.column, out.alarm) != expected:
        raise AssertionError(("timing", empty, out.column, out.alarm, expected))
    if edit is None and empty != out.vacancy:
        raise AssertionError(("off-cycle vacancy", empty, out.vacancy))
    return Trial(out, empty, writes, edit, through)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("n", type=int)
    cli.add_argument("tail", choices=TAILS)
    cli.add_argument("--laps", type=int, default=3)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--erase", type=int, help="on 11, change the pending write at this lap")
    cli.add_argument("--insert", type=int, choices=(10, 11), help="on 1, raise this length pin")
    args = cli.parse_args()
    run = replay(args.n, args.tail, args.laps, args.backend, erase=args.erase, insert=args.insert)
    print("edit", run.edit, "through", run.through)
    print("first writes", run.writes[:8])
    print("empty", run.empty, "five-site test", run.physical.vacancy)
    print("site 4 triple", run.physical.column, "0011", run.physical.alarm)
