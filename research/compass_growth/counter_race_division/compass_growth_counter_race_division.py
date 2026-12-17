"""Repeated radix-13 division by an ordinary two-counter machine.

All physical probes are assembled from the full list of numeral prefixes.
The detector observes 0011 continuously at the same four sites. The source
program, branch labels and stopping time are absent from the encoder.
"""

import argparse
from dataclasses import dataclass

from research.compass_growth.counter_joint.compass_growth_counter_joint import FRONT, MACHINE as JOINT
from research.compass_growth.counter_race.compass_growth_counter_race import Event, bit, upper
from research.compass_growth.counter_race_cancel.compass_growth_counter_race_cancel import growth, meet, start_growth
from research.compass_growth.counter_race_feedback.compass_growth_counter_race_feedback import Inverse, pair_history, visit
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two_ray.overview.two_ray import State


def machine(p):
    if p < 0:
        raise ValueError("negative parameter")
    first, down, up_x, reload_x, up_y, bonus, stop, grow = labels(p)
    table = [("decX", i+1, stop) for i in range(p)]
    table.extend((("decX", stop, first), ("decY", down+1, bonus)))
    for r in range(13):
        table.append(("decY", up_x if r == 12 else down+r+1,
                      stop if r in (1, 3, 7, 8, 11, 12) else reload_x))
    table.extend((("incX", down), ("decX", up_y, first), ("incY", reload_x),
                  ("incX", grow), ("halt",)))
    shift = grow-len(FRONT)
    table.extend((op, *(q+shift for q in targets)) for op, *targets in JOINT[len(FRONT):])
    return tuple(table)


def labels(p):
    return (p+1, p+2, p+15, p+16, p+17, p+18, p+19, p+20)


@dataclass(frozen=True)
class Interval:
    origin: int
    count: int
    stride: int

    def index(self, i):
        return self.origin+self.stride*i

    @property
    def end(self):
        return self.index(self.count)


def plan(y):
    """Each positive prefix gets a unit-stride and a 13-stride interval."""
    if y < 0:
        raise ValueError("negative amount")
    m = 2
    while y:
        yield Interval(m, y, 1)
        y //= 13
        m += 13*(y+2)
        yield Interval(m, y, 13)
        m += 13*(y+1)
    yield Interval(m, 0, 1)


def times(p, slots):
    return [meet(p)]+[visit(p, interval.end)+11 for interval in slots]


def start(horizon):
    return 6-143*(1+32*horizon//143)


def field(p, timeline, lo):
    """Repeated lower pullbacks in temporal columns.

    Data index i holds site lo+s+i on the row at tick s. This convention
    keeps an entire moving column at one index during a pullback. The
    next lower continuation supplies the endpoint for every site below 6.
    """
    end = timeline[-1]
    data = bytearray(bit(12+39*end+j) for j in range(lo+end, 6))
    for s, t in reversed(list(zip(timeline, timeline[1:]))):
        d = t-s
        data.extend(bytes(d))
        inner, outer = pair_history(t)
        probe = Inverse(d, inner >> s, outer >> s)
        top = 16-t-lo
        for k in range(top+1, len(data)):
            data[k] = bit(12+lo+40*s+k)
        data[top], data[top-1] = probe.b & 1, probe.a & 1
        for k in range(top-2, top-11, -1):
            data[k] = probe.column(42 >> (k-top+10) & 1)
        for k in range(top-11, -1, -1):
            data[k] = probe.column(data[k])

    c = meet(p)
    top = 6-c-lo
    a, b = (sum(bit(18-c+j+40*t) << t for t in range(c)) for j in (1, 2))
    cmp = Inverse(c, a, b)
    data.append(cmp.column(1))
    for k in range(top-1, -1, -1):
        data[k] = cmp.column(data[k])
    data.extend(bit(12+j) for j in range(6-c+1, 0))
    return data.translate(bytes.maketrans(bytes((0, 1)), b"01")).decode("ascii")


def encode(p, x, y, *, lo=None):
    """Full finite patch by default. A requested lower crop omits unused columns."""
    if min(p, x, y) < 0:
        raise ValueError("negative parameter or register")
    timeline = times(p, plan(y))
    left = start(timeline[-1])
    if lo is not None:
        left = max(left, min(lo, -timeline[-1]))
    wall = "".join(str(bit(11+left-j)) for j in range(143))
    return Row(field(p, timeline, left)+upper(x+1), left, wall)


@dataclass(frozen=True)
class Trial:
    backend: str
    events: tuple
    sockets: tuple
    first: int | None
    through: int
    edit: tuple | None


def replay(p, x, y, legs=0, backend="auto", *, flip=None, full=False):
    if min(p, x, y, legs) < 0:
        raise ValueError("negative parameter, register or legs")
    slots = tuple(plan(y))
    timeline = times(p, slots)
    table = machine(p)
    first_pc, down, up_x, reload_x, up_y, bonus, stop, grow = labels(p)
    through = timeline[-1]+35
    windows = []
    for i in range(min(p, x)+1):
        t = meet(i)
        windows.extend(((t-1, 12, 3), (t, 6, 8), (t+1, 7, 1)))
    for slot in slots:
        for i in range(slot.count+1):
            t = visit(p, slot.index(i))
            windows.extend(((t, 4, 4), (t+1, 5, 2)))
        windows.append((visit(p, slot.end)+15, 8, 3))
    extra, end = growth(timeline[-1]+10, legs)
    through = max(through, end)
    windows.extend(extra)
    alarms = [(t, -2, 4) for t in range(through+1)]
    windows = sorted(set(windows+alarms))
    row = encode(p, x, y, lo=None if full else min(j-t for t, j, _ in windows))
    edit = None
    if flip is not None:
        index, site = flip
        if not 0 <= index < len(slots) or site not in (4, 5, 8) or p != x:
            raise ValueError("expected a valid probe index and site 4, 5 or 8 after equality")
        edit = visit(p, slots[index].end)+(15 if site == 8 else 0), site
    name, bits = sample(row, windows, backend, flip=edit)
    z = dict(zip(windows, bits))
    first = next((t for t, j, w in alarms if z[t, j, w] == "0011"), None)
    if edit is not None:
        return Trial(name, (), (), first, through, edit)

    state = State(0, x, y)
    events, sockets = [], []

    def record(tick, pins, written, nxt):
        nonlocal state
        if nxt != state.step(table):
            raise AssertionError(("instruction", tick, state, pins, written, nxt))
        events.append(Event(tick, state, pins, written, nxt))
        state = nxt

    def result(expected):
        if first != expected:
            raise AssertionError(("first hit", first, expected))
        return Trial(name, tuple(events), tuple(sockets), first, through, None)

    i = 0
    while True:
        t = meet(i)
        pins, port = z[t-1, 12, 3], z[t, 6, 8]
        right, left = int(port[-1]), int(z[t+1, 7, 1])
        if pins != "00"+str(right) or port != str(left)+"000100"+str(right):
            raise AssertionError(("comparison", t, pins, port, left, right))
        pc = stop if left != right else first_pc if left else i+1
        record(t, port, right, State(pc, max(0, state.x-1), state.y))
        if left or right:
            break
        i += 1
    if state.pc == stop:
        return result(t+(23 if right else 34))

    for slot in slots:
        i = 0
        while True:
            t = visit(p, slot.index(i))
            pins = z[t, 4, 4]
            control, zero = (1-int(v) for v in z[t+1, 5, 2])
            if pins[1:] != str(zero)+"01" or int(pins[0]) != control*zero:
                raise AssertionError(("contact", t, pins, control, zero))
            if state.pc == reload_x:
                pc = first_pc if zero else up_y
                record(t, pins, zero, State(pc, max(0, state.x-1), state.y))
                if not zero:
                    record(t+1, "", None, State(reload_x, state.x, state.y+1))
            elif state.pc == first_pc or down <= state.pc < up_x:
                if zero:
                    pc = bonus if state.pc == first_pc else stop if control else reload_x
                else:
                    pc = down+1 if state.pc == first_pc else state.pc+1
                record(t, pins, zero, State(pc, state.x, max(0, state.y-1)))
                if pc == up_x:
                    record(t+1, "", None, State(down, state.x+1, state.y))
            else:
                raise AssertionError(("unexpected label", state))
            if zero:
                sockets.append((t, pins))
                break
            i += 1
        if state.pc == stop:
            return result(t+20)
        if z[t+15, 8, 3] != "000":
            raise AssertionError(("missing regeneration", t))
    if state.pc != bonus:
        raise AssertionError(("missing empty prefix", state))

    def read(cursor):
        pc, a, b = cursor.read(8)
        return State(pc-len(FRONT)+grow, a, b)

    c = start_growth()
    record(t+12, "", None, read(c))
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
    return result(None)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for amount in ("p", "x", "y"):
        parser.add_argument(amount, type=int)
    parser.add_argument("--legs", default=0, type=int)
    parser.add_argument("--full", action="store_true", help="materialize the entire exterior bound")
    parser.add_argument("--trace", action="store_true", help="print every source instruction")
    parser.add_argument("--flip", type=int, nargs=2, metavar=("PROBE", "SITE"))
    parser.add_argument("--backend", default="auto",
                        choices=("auto", "python", "scalar", "avx2", "avx512"))
    args = parser.parse_args()
    q = replay(args.p, args.x, args.y, args.legs, args.backend, flip=args.flip, full=args.full)
    if args.trace:
        for event in q.events:
            print(event.tick, event.state, event.pins, event.written, "next", event.result)
    print("zero contacts", q.sockets)
    print("instructions", len(q.events), "edit", q.edit, "first 0011", q.first,
          "checked through", q.through)
