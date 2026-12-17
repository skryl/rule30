"""A physical equality marker can gate the next independent decrement loop.

P is fixed by the ordinary two-counter table. Negative sites use P and Y.
Nonnegative sites use X. The feed-only diagnostic omits the comparison
marker, leaving the second signal on a periodic wall.
"""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.compass_growth.counter_joint.compass_growth_counter_joint import FRONT, MACHINE as JOINT
from research.compass_growth.counter_race.compass_growth_counter_race import Event, bit, upper
from research.compass_growth.counter_race_cancel.compass_growth_counter_race_cancel import growth, meet, start_growth
from research.compass_growth.counter_stop.compass_growth_counter_stop import LEFT
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two_ray.overview.two_ray import State


def visit(p, i):
    return meet(p)+135+11*i


def start(p, y):
    return 6-143*(64*(p+1)+34+3*y)


def machine(p):
    if p < 0:
        raise ValueError("negative comparison parameter")
    drain, bonus, stop, grow = p+1, p+14, p+15, p+16
    shift = grow-len(FRONT)
    table = [("decX", i+1, stop) for i in range(p)]
    table.append(("decX", stop, drain))
    for r in range(13):
        table.append(("decY", drain+(r+1) % 13, stop if r in (0, 1, 3, 5, 9, 10) else bonus))
    table.extend((("incX", grow), ("halt",)))
    table.extend((op, *(q+shift for q in labels)) for op, *labels in JOINT[len(FRONT):])
    return tuple(table)


def pair_history(ticks):
    """The lower literal and the discrepancy at ticks 0..T-1, in isolation."""
    edge = 15-ticks
    carry = 0
    inner = outer = 0
    for t in range(ticks):
        q = 12+edge+40*t
        v = 1-bit(q+1)
        inner |= carry << t
        outer |= v << t
        if t+1 < ticks:
            carry ^= v | bit(q+2)
    return inner, outer


class Inverse:
    """Backwards Rule 30 on a time interval, one spatial column at a time."""

    def __init__(self, ticks, a, b):
        self.mask = (1 << ticks)-1
        self.shifts = tuple(1 << i for i in range((ticks-1).bit_length()))
        self.a, self.b = a, b

    def column(self, pad):
        v = self.a | self.b
        for d in self.shifts:
            v ^= v >> d
        if pad:
            v ^= self.mask
        self.a, self.b = v, self.a
        return v & 1


@lru_cache(maxsize=32)
def field(p, y, alone=False):
    """Compute the two lower strips from time columns. No X or branch labels.

    In ordinary mode the lower strip is pulled back to the comparison,
    then continued down the earlier comparison guard. Only sites to the
    left of its incoming discrepancy require this second inverse.
    """
    lo = start(p, y)
    c = 0 if alone else meet(p)
    ticks = visit(p, y)+11
    ray = 16-ticks
    inner, outer = pair_history(ticks)
    data = bytearray(-lo)
    if alone:
        for j in range(ray+1, 0):
            data[j-lo] = 48+bit(12+j)
    else:
        first = 6-c
        for j in range(first+1, 0):
            data[j-lo] = 48+bit(12+j)
        a, b = (sum(bit(12+first+n+40*t) << t for t in range(c)) for n in (1, 2))
        prior = Inverse(c, a, b)
        for j in range(first, ray, -1):
            data[j-lo] = 48+prior.column(1 if j == first else bit(129+j+c))

    probe = Inverse(ticks-c, inner >> c, outer >> c)
    for j in range(ray, lo-1, -1):
        n = ray-j
        if n < 2:
            out = (outer if not n else inner) >> c & 1
        else:
            pad = (42 >> (10-n) & 1) if n <= 10 else bit(262-n)
            out = probe.column(pad)
        data[j-lo] = 48+(out if alone else prior.column(out))
    return data.decode("ascii")


def encode(p, x, y, *, alone=False):
    if min(p, x, y) < 0:
        raise ValueError("negative parameter or counter")
    if alone:
        return Row(field(p, y, True), start(p, y), LEFT,
                   "".join(str(bit(12+j)) for j in range(143)))
    return Row(field(p, y)+upper(x+1), start(p, y), LEFT)


@dataclass(frozen=True)
class Trial:
    backend: str
    events: tuple
    first: int | None
    through: int
    markers: int
    edit: tuple | None


def replay(p, x, y, legs=0, backend="auto", *, alone=False, flip=None):
    """Advance one raw board, recording every detector tick and source visit."""
    if legs < 0 or flip not in (None, 4, 5) or flip is not None and (alone or x != p):
        raise ValueError("use nonnegative legs and flip 4 or 5 only at a joined contact")
    row = encode(p, x, y, alone=alone)
    table = machine(p)
    t0, last = meet(p), visit(p, y)
    through = meet(min(p, x))+34
    windows, markers = [], []
    for i in range(min(p, x)+1):
        t = meet(i)
        windows.extend(((t-1, 12, 3), (t, 6, 8), (t+1, 7, 1)))
    edit = (last, flip) if flip is not None else None
    if x == p or alone:
        through = last+34
        if not alone:
            markers = [(t, 8, 3) for t in range(t0+7, last, 11)]
        if legs:
            extra, end = growth(last+21, legs)
            windows.extend(extra)
            through = max(through, end)
        for i in range(y+1):
            t = visit(p, i)
            windows.extend(((t, 4, 4), (t+1, 5, 2)))
    alarms = [(t, -2, 4) for t in range(through+1)]
    windows = sorted(set(windows+alarms+markers))
    name, raw = sample(row, windows, backend, flip=edit)
    z = dict(zip(windows, raw))
    first = next((q[0] for q in alarms if z[q] == "0011"), None)
    if any(z[q] != "000" for q in markers):
        raise AssertionError("missing comparison marker")
    if alone:
        if first is not None:
            raise AssertionError(("standalone", first))
        return Trial(name, (), first, through, 0, None)
    if edit is not None:
        return Trial(name, (), first, through, len(markers), edit)

    events, state = [], State(0, x, y)
    drain, bonus, stop, grow = p+1, p+14, p+15, p+16

    def record(tick, pins, written, nxt):
        nonlocal state
        if nxt != state.step(table):
            raise AssertionError(("instruction", tick, state, pins, written, nxt))
        events.append(Event(tick, state, pins, written, nxt))
        state = nxt

    i = 0
    while True:
        t = meet(i)
        pins, port = z[t-1, 12, 3], z[t, 6, 8]
        right, left = int(port[-1]), int(z[t+1, 7, 1])
        if pins != "00"+str(right) or port != str(left)+"000100"+str(right):
            raise AssertionError(("raw contact", t, pins, port, left, right))
        pc = stop if left != right else drain if left else i+1
        record(t, port, right, State(pc, max(0, state.x-1), state.y))
        if left or right:
            break
        i += 1
    if state.pc == stop:
        if first != t+(23 if right else 34):
            raise AssertionError(("mismatch", t, first))
        return Trial(name, tuple(events), first, through, 0, None)

    i = 0
    while True:
        t = visit(p, i)
        pins = z[t, 4, 4]
        control, zero = (1-int(v) for v in z[t+1, 5, 2])
        if pins[1:] != str(zero)+"01" or int(pins[0]) != control*zero:
            raise AssertionError(("second contact", t, pins, control, zero))
        pc = (stop if control else bonus) if zero else drain+(i+1) % 13
        record(t, pins, zero, State(pc, 0, max(0, state.y-1)))
        if zero:
            break
        i += 1
    if state.pc == stop:
        if first != t+20:
            raise AssertionError(("joint halt", t, first))
        return Trial(name, tuple(events), first, through, len(markers), None)
    if first is not None:
        raise AssertionError(("false report", first))

    def read(c):
        q, a, b = c.read(8)
        return State(q-len(FRONT)+grow, a, b)

    c = start_growth()
    record(t+1, "", None, read(c))
    t += 21
    while legs:
        j = c.active
        pins = z[t, j-1, 3]
        a, sig, b = map(int, pins)
        w = int(z[t+1, j+1-c.fast, 1])
        live = a == 1 and b == sig if c.fast else b == 1
        if not live or w == sig or (sig == c.fast) != (j == 8) or read(c) != state:
            raise AssertionError(("growth", t, state, pins, w))
        delay, nxt, idle = c.follow(8, sig, w)
        record(t, pins, w, read(nxt))
        if idle is not None:
            for k in range(0, 8-idle+1, 143):
                if (int(z[t+k, idle+k, 1]) == c.fast) != (idle+k == 8):
                    raise AssertionError(("return", t+k, idle+k))
            legs -= 1
        c, t = nxt, t+delay
    return Trial(name, tuple(events), first, through, len(markers), None)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for amount in ("p", "x", "y"):
        parser.add_argument(amount, type=int)
    parser.add_argument("--legs", default=0, type=int)
    parser.add_argument("--backend", default="auto",
                        choices=("auto", "python", "scalar", "avx2", "avx512"))
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--alone", action="store_true", help="second probe on a bare wall")
    mode.add_argument("--flip", type=int, choices=(4, 5), help="single edit on the last Y visit")
    args = parser.parse_args()
    q = replay(args.p, args.x, args.y, args.legs, args.backend, alone=args.alone, flip=args.flip)
    for event in q.events:
        if event.state.pc < args.p+16:
            print(event.tick, event.state, event.pins, event.written, "next", event.result)
    print("markers", q.markers, "edit", q.edit, "first 0011", q.first, "checked through", q.through)
