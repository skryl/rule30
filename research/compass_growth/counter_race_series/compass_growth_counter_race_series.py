"""A stream of X refills with repeated raw tests of the unspent Y.

The table controls the locations of the read sites and the instruction
schedule. No refill, restart, or other change is applied to the orbit.
"""

import argparse
from dataclasses import dataclass

from research.compass_growth.counter_race.compass_growth_counter_race import BACK, MACHINE, Cursor, Event, bit, encode as launch
from research.compass_growth.counter_race.compass_growth_counter_race import growth_windows, read, start, upper
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two_ray.overview.two_ray import State, validate


def fee(n):
    return n//286+1


@dataclass(frozen=True)
class Layer:
    pc: int
    fill: int
    lead: int
    future: int
    site: int


@dataclass(frozen=True)
class Device:
    table: tuple
    layers: tuple
    lead: int
    future: int
    stride: int

    @property
    def entry(self):
        return self.layers[0].pc if self.layers else 0

    def fields(self, x, y):
        if min(x, y) < 0:
            raise ValueError("negative operand")
        return self.lead+self.stride*(x+self.future), self.lead+self.stride*y


def compile_table(refills):
    if any(n < 0 for n in refills):
        raise ValueError("negative refill")
    table, stages = list(MACHINE), []
    s = 1+sum(map(fee, refills))
    lead = total = entry = 0
    for n in reversed(refills):
        pc = len(table)
        lead += fee(n)
        total += n
        stages.append(Layer(pc, n, lead, total, -44-286*(lead+s*total)))
        table.extend((("decX", pc+1, pc+2 if n else entry), ("decY", pc, 3)))
        table.extend(("incX", pc+3+i if i+1 < n else entry) for i in range(n))
        entry = pc
    device = Device(tuple(table), tuple(reversed(stages)), lead, total, s)
    validate(device.table, State(entry, 0, 0))
    return device


def encode(refills, x, y):
    """The full patch, independent of how long it will be observed."""
    return launch(*compile_table(refills).fields(x, y))


def cropped(a, b, lo):
    """Generate the exact portion at and above lo. No read can use a lower bit."""
    t = 286*a+55
    j = 11-t
    if lo <= start(a):
        return launch(a, b)
    width = max(0, j-lo+1)
    length = (width+7)//8
    prefix = ""
    if width:
        q = bytearray(sum(bit(23-8*i-k) << k for k in range(8)) for i in range(length))
        q[0] ^= 1
        for d in range(1, t+1):
            p = 2*bit(24-40*d)+bit(25-40*d)
            for i, u in enumerate(q):
                q[i] = BACK[p][u]
                p = q[i] >> 6
        prefix = f"{int.from_bytes(q, 'little'):0{8*length}b}"[-width:]
    wall = "".join(str(bit(12+i)) for i in range(max(lo, j+1), 0))
    return Row(prefix+wall+upper(b), lo)


@dataclass(frozen=True)
class Handoff:
    tick: int
    instructions: int
    state: State
    low: int
    high: int


@dataclass(frozen=True)
class Trial:
    backend: str
    through: int
    first: int | None
    events: tuple
    handoffs: tuple


def requests(device, x, y, legs):
    a, b = device.fields(x, y)
    windows = []
    for i in range(min(a, b)+1):
        t = 286*i
        windows.extend(((t+25, 0, 3), (t+26, 1, 1), (t+52, 2, 3), (t+53, 3, 1)))
        for stage in device.layers:
            if i+stage.lead+device.stride*stage.future <= a:
                windows.extend(((t, stage.site, 3), (t+1, stage.site+1, 1)))
    used = lead = 0
    for stage in device.layers:
        if x+used <= y:
            lead += fee(stage.fill)
            i = lead+device.stride*(x+used)
            low, high = -44-286*(a-i), 14+143*(b-i)
            windows.append((286*i, low, high-low+1))
        used += stage.fill
    through = 286*b+26
    if a < b:
        windows.append((286*a+55, 6, 8))
        tail, through = growth_windows(286*a+64, y-x-device.future, legs)
        windows.extend(tail)
    receiver = [(t, -2, 4) for t in range(through+1)]
    windows = sorted(set(q for q in windows+receiver if q[0] <= through))
    return windows, receiver, through


def replay(refills, x, y, legs=0, backend="auto", *, full=False):
    if legs < 0:
        raise ValueError("negative legs")
    dev = compile_table(refills)
    a, b = dev.fields(x, y)
    windows, receiver, through = requests(dev, x, y, legs)
    lo = min(j-t for t, j, _ in windows)
    row = launch(a, b) if full else cropped(a, b, lo)
    name, raw = sample(row, windows, backend)
    z = dict(zip(windows, raw))
    first = next((q[0] for q in receiver if z[q] == "0011"), None)
    events, visits = [], []
    state = State(dev.entry, x, y)

    def record(tick, pins, written, nxt):
        nonlocal state
        if nxt != state.step(dev.table):
            raise AssertionError(("instruction", tick, state, pins, written, nxt))
        events.append(Event(tick, state, pins, written, nxt))
        state = nxt

    def y_test(i):
        t = 286*i+25
        pins, w = z[t, 0, 3], int(z[t+1, 1, 1])
        if pins != "10"+str(1-w):
            raise AssertionError(("Y", i, pins, w))
        target = dev.table[state.pc][1+w]
        record(t, pins, w, State(target, state.x, 0 if w else state.y-1))
        return w

    def stopped():
        if state.pc != 3 or first != through or through != 286*b+26:
            raise AssertionError(("verdict", state, first, through))
        return Trial(name, through, first, tuple(events), tuple(visits))

    i = 0
    for stage in dev.layers:
        while True:
            t, j = 286*i, stage.site
            pins, w = z[t, j, 3], int(z[t+1, j+1, 1])
            if state.pc != stage.pc or pins != str(1-w)+"01":
                raise AssertionError(("X front", i, state, pins, w))
            target = dev.table[state.pc][2-w]
            record(t, pins, w, State(target, state.x-1 if w else 0, state.y))
            if not w:
                break
            if y_test(i+stage.lead):
                return stopped()
            i += dev.stride
        for m in range(stage.fill):
            record(t+m+1, "", None, State(dev.table[state.pc][1], state.x+1, state.y))
        i += fee(stage.fill)
        l, r = -44-286*(a-i), 14+143*(b-i)
        word = z[286*i, l, r-l+1]
        if (int(word[0]) == bit(12+l) or int(word[-1]) == bit(12+r) or
                any(int(ch) != bit(12+j) for j, ch in enumerate(word[1:-1], l+1))):
            raise AssertionError(("span", i, l, r))
        h, g = stage.lead-fee(stage.fill), stage.future-stage.fill
        left = ((-44-l)//286-h)//dev.stride-g
        right = ((r-14)//143-h)//dev.stride
        if (left, right) != (state.x, state.y):
            raise AssertionError(("handoff", state, l, r))
        visits.append(Handoff(286*i, len(events), state, l, r))

    while not y_test(i):
        t = 286*i+52
        pins, w = z[t, 2, 3], int(z[t+1, 3, 1])
        if pins != "00"+str(w):
            raise AssertionError(("last X", t, pins, w))
        record(t, pins, w, State(0, state.x-1, state.y) if w else State(2, 0, state.y))
        if not w:
            break
        i += dev.stride
    if state.pc == 3:
        return stopped()
    t = 286*i+55
    if first is not None or z[t, 6, 8] != "00001101":
        raise AssertionError(("shield", t, first))
    c = Cursor(1, 1, 0, 8-572*(state.y+1), 8, 8)
    record(t, "", None, read(c))
    t += 9
    while legs:
        j = c.active
        pins = z[t, j-1, 3]
        l, signal, r = map(int, pins)
        w = int(z[t+1, j+1-c.fast, 1])
        live = l == 1 and r == signal if c.fast else r == 1
        if not live or w == signal or (signal == c.fast) != (j == 8) or read(c) != state:
            raise AssertionError(("growth", t, state, pins, w))
        delay, nxt, idle = c.follow(8, signal, w)
        record(t, pins, w, read(nxt))
        if idle is not None:
            for k in range(0, 8-idle+1, 143):
                if (int(z[t+k, idle+k, 1]) == c.fast) != (idle+k == 8):
                    raise AssertionError(("return", t+k, idle+k))
            legs -= 1
        c, t = nxt, t+delay
    if t != through:
        raise AssertionError(("calendar", t, through))
    return Trial(name, through, first, tuple(events), tuple(visits))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("refill", type=int, nargs="*")
    parser.add_argument("--legs", default=0, type=int)
    parser.add_argument("--backend", default="auto",
                        choices=("auto", "python", "scalar", "avx2", "avx512"))
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    trial = replay(args.refill, args.x, args.y, args.legs, args.backend, full=args.full)
    for v in trial.handoffs:
        print(v)
    print("first 0011", trial.first, "checked through", trial.through, "end", trial.events[-1].result)
