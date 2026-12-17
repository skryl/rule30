"""Independent cyclic-tag data, a generated XOR and a stationary Rule 30 alarm.

The encoder receives an ordinary tape. One input field depends on x
and the length only. A single site installs y. The observer checks the
spatial pattern 10011 at sites 5..9 on every tick.
"""

import argparse
from collections import deque
from dataclasses import dataclass
from functools import lru_cache
from typing import NamedTuple

from research.compass_growth.counter_race.compass_growth_counter_race import BACK, LEFT, bit
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary


T = ("1000", "0100")
U = tuple(t+"0"*14 for t in T)
PROGRAM = Program(("0000", "000000", *T, *T, T[1], T[0],
                   U[0], "", U[1], "", *U, U[1], U[0], "", ""))
ALARM = "10011"


def pair(b):
    return "01" if b else "10"


def word(n, y, x):
    if n < 0 or y not in (0, 1) or x not in (0, 1):
        raise ValueError("expected a nonnegative index and two bits")
    return pair(y)+pair(x)+"0"*(144*(n+1)-4)


@dataclass(frozen=True)
class Layout:
    length: int

    def __post_init__(self):
        if self.length <= 0 or self.length % 144:
            raise ValueError("length must be a positive multiple of 144")

    @property
    def edge(self):
        return -self.length-6

    @property
    def date(self):
        return self.length+17

    @property
    def low(self):
        return 4-32*self.date-(390-71*self.date) % 143

    def contact(self, k):
        return self.length+15+18*k, 6+18*k


def template(x, i):
    if i < 4:
        return bit(408+i-4)
    return int(i in (4, 5, 9, 11) or (i == 10 and x))


@lru_cache(maxsize=32)
def foundation(length, x):
    """Pull back the safe wall with a blank eastern exterior.

    The byte lookup inverts eight local updates from east to west.
    Its initial right pair is zero on every pass.
    """
    g = Layout(length)
    width = g.edge-g.low+1
    size = (width+7)//8
    data = bytearray(sum(template(x, 11-8*i-j) << j for j in range(8))
                     for i in range(size))
    for _ in range(g.date):
        state = 0
        for i, u in enumerate(data):
            out = BACK[state][u]
            data[i] = out
            state = out >> 6
    return f"{int.from_bytes(data, 'little'):0{size*8}b}"[-width:]


def encode(tape):
    g = Layout(len(binary(tape)))
    if tape[:2] not in ("10", "01") or tape[2:4] not in ("10", "01") or "1" in tape[4:]:
        raise ValueError("expected two complementary pairs followed by zeros")
    base = foundation(len(tape), int(tape[3]))
    return Row(base[:-2]+tape[0]+base[-1], g.low, LEFT)


def plain(length, y, x):
    """Four-site version for the first-high test, with both exteriors blank."""
    return Row(f"{1-x}0{1-y}1", -length-9)


def first_high_alarm(stream):
    """Five-state test on one raw column. It tests once, then retires."""
    state = 0
    for t, b in enumerate(stream):
        if state == 3 and b == "1":
            return t
        if state:
            state = min(4, state+1)
        elif b == "1":
            state = 1
    return None


class Reading(NamedTuple):
    initial: str
    stored: str
    test: str
    detector: tuple
    moving: str
    moving_sites: tuple


def measure(row, layout, through, backend="auto", flip=None):
    """Record all five detector cells and all diagnostic bits on the same run."""
    windows = [(0, layout.edge-3, 4)]
    moving = tuple(-9+max(0, t-layout.length) for t in range(through+1))
    for t, q in enumerate(moving):
        windows.extend(((t, -6, 1), (t, 0, 1), (t, 5, 5), (t, q, 1)))
    _, values = sample(row, windows, backend, flip=flip)
    if flip:
        # orbits.sample reports the current row before applying any edit.
        for i, (tick, site, size) in enumerate(windows):
            if tick > flip[0]:
                break
            if tick == flip[0] and site <= flip[1] < site+size:
                j = flip[1]-site
                u = values[i]
                values[i] = u[:j]+str(1-int(u[j]))+u[j+1:]
    return Reading(values[0], "".join(values[1::4]), "".join(values[2::4]),
                   tuple(values[3::4]), "".join(values[4::4]), moving)


def observe(reading):
    """Optional complete head readout, with three samples of lookahead.

    Initial contacts give the two leading pairs. The first high at -6
    starts a local four-bit read and a probe moving one cell east per
    tick. Each loop reads a new moving sample. The spatial alarm has no
    dependence on this moving observer.
    """
    initial = reading.initial
    yield from pair(initial[2] == "0")+pair(initial[0] == "0")
    step = 0
    for t in range(4, len(reading.stored)-3):
        if step == 0:
            if reading.stored[t] == "0":
                yield "0"
                continue
            y, x = int(reading.stored[t+1]), int(reading.stored[t+3])
            step = 1
            pending = deque("0"*(4+2*y)+T[x])
        if step == 1 and not pending:
            value = int(reading.test[t+1-2*y])
            pending.extend(T[value])
            step = 2
        if step == 2 and not pending:
            if value:
                return
            step = 3
        if step == 3 and not pending:
            pending.extend(U[int(reading.moving[t+3-2*y])])
        yield pending.popleft()


class Trial(NamedTuple):
    row: Row
    reading: Reading
    items: tuple
    halted: bool
    first: int | None
    transformed: str
    loop: str


def verify(tape, report):
    """Independent annotated FIFO, run only after the measurements."""
    q = deque((b, -1, i) for i, b in enumerate(tape))
    items = []
    for i, symbol in enumerate(observe(report)):
        if not q:
            raise AssertionError(("report after source exhaustion", i))
        cell = q.popleft()
        if cell[0] != symbol:
            raise AssertionError(("head", i, symbol, cell))
        items.append(cell)
        if cell[0] == "1":
            q.extend((b, i, j) for j, b in enumerate(PROGRAM.rules[i % 18]))
    return tuple(items), not q


def replay(n, y, x, *, laps=12, backend="auto"):
    if laps < 1:
        raise ValueError("expected at least one possible loop")
    tape = word(n, y, x)
    g = Layout(len(tape))
    z = encode(tape)
    raw = measure(z, g, g.date+18*laps+4, backend)
    first = next((i for i, w in enumerate(raw.detector) if w == ALARM), None)
    items, halted = verify(tape, raw)
    length = g.length
    stored = raw.stored.index("1")
    test = raw.test.index("1")
    if (stored, test) != (length, length+6):
        raise AssertionError("unexpected front arrival")
    if raw.moving_sites != tuple(-9+max(0, t-stored) for t in range(len(raw.stored))):
        raise AssertionError("moving path did not launch at the first station pulse")
    a = raw.stored[stored+3]
    b = raw.test[test+3]
    if raw.stored[stored:stored+4] != f"1{y}0{x}" or raw.test[test:test+4] != f"1{y}0{x ^ y}":
        raise AssertionError("wrong incoming or transformed burst")
    if raw.detector[g.date][3] != b:
        raise AssertionError("the generated bit did not reach site 8")
    start = length+4+2*y
    if items[start+1] != (a, 2+x, 1) or items[start+5] != (b, start+x, 1):
        raise AssertionError("generated symbol has the wrong writer")
    if halted != (b == "1") or first != (g.date if halted else None):
        raise AssertionError(("verdict", halted, first, b))
    if first_high_alarm(raw.test) != (length+9 if halted else None):
        raise AssertionError("the single-column test disagreed")
    if halted and len(items) != start+8:
        raise AssertionError("wrong empty date")
    loop = []
    if not halted:
        producer = start+4
        for k in range(laps):
            t, site = g.contact(k)
            u = raw.moving[t]
            i = start+8+18*k
            if raw.moving_sites[t] != site or items[i+1] != (u, producer, 1):
                raise AssertionError(("later child", k, items[i+1]))
            loop.append(u)
            producer = i+int(u)
    return Trial(z, raw, items, halted, first, b, "".join(loop))


class Change(NamedTuple):
    event: tuple
    test: str
    detector: str
    loop: str


def interrupts(n, y, x, *, laps=6, backend="auto"):
    """Flip one control cell, or the generated test at site zero."""
    if laps < 1:
        raise ValueError("expected at least one possible loop")
    tape = word(n, y, x)
    length = len(tape)
    z = encode(tape)
    g = Layout(length)
    changes = []
    for flip in (None, (length, -7), (length+9, 0)):
        raw = measure(z, g, g.date+18*laps, backend, flip)
        b = str(x ^ y ^ int(flip is not None))
        got = raw.detector[g.date]
        if raw.test[length+9] != b or (got == ALARM) != (b == "1"):
            raise AssertionError(("failed intervention", flip, b, got))
        if ALARM in raw.detector[:g.date] or raw.stored[length+3] != str(x):
            raise AssertionError("earlier test changed")
        if raw.stored[length+1] != str(y ^ int(flip == (length, -7))):
            raise AssertionError("wrong control")
        loop = "".join(raw.moving[g.contact(k)[0]] for k in range(laps))
        changes.append(Change(flip, b, got, loop))
    if any(a == b for a, b in zip(changes[0].loop, changes[2].loop)):
        raise AssertionError("the generated flip missed a later contact")
    return tuple(changes)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("n", type=int)
    cli.add_argument("yx", choices=("00", "01", "10", "11"))
    cli.add_argument("--laps", type=int, default=12)
    cli.add_argument("--interrupt", action="store_true")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    y, x = map(int, args.yx)
    trial = replay(args.n, y, x, laps=args.laps, backend=args.backend)
    print("generated", trial.transformed, "first alarm", trial.first, "halted", trial.halted)
    print("commands", len(trial.items), "later bits", trial.loop)
    if args.interrupt:
        for change in interrupts(args.n, y, x, backend=args.backend):
            print(change)
