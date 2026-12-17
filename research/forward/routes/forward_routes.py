"""Four adjacent returning registers and a sampled Rule 30 alarm.

Short examples use complete returns. Long-distance examples only
replay the common finite window, for hypothetical return coefficients.
The Lean proof covers every possible choice of those coefficients.
"""
from argparse import ArgumentParser
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache

from research.forward.balance.forward_balance import short as short_balance
from research.forward.reach.forward_reach import program
from research.forward.switch.forward_switch import later, stream
from research.general.orbits.orbits import EXE, sample
from research.general.ring_scan.ring_scan import bits, direct, push, text
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Plan:
    load: int
    route: int
    shift: int
    bias: int
    swap: int
    sign: int
    tails: tuple

    def dates(self, phase, mode):
        t = self.tails[phase]
        return self.load, self.route, t[0], t[1+mode % 4], t[5+mode]

    def select(self, v):
        a, b, c, d = v
        q = b ^ self.swap
        return 1-a, b, c ^ q, d ^ q ^ 1

    def merge(self, v):
        a, b, c, d = v
        return a, b, c, d ^ c ^ self.sign


def update(v, mode):
    """One full return on the four loaded raw cells."""
    a, b, c, d = v
    y, p, z, q, r = bits(mode, 5)
    return 1-a, 1-b, c ^ y ^ (b & p), d ^ z ^ (b & q) ^ (c & r)


def tail(table, loaded, selected, date, mask, sign, bound):
    """For one A phase, find dates independent of all B,C,D inputs."""
    a, b, c, d = (w & mask for w in loaded)
    s = selected[2] & mask
    t = (selected[3] & mask) ^ s ^ (mask*sign)
    x = a ^ mask
    u = later(table.get((x, b, s, t), ()), date, bound)
    if u > bound:
        return None
    cs = (c, c ^ mask, c ^ b, c ^ b ^ mask)
    correct = tuple(later(table.get((x, b, j, t), ()), u, bound) for j in cs)
    if max(correct) > bound:
        return None
    ends = []
    for diff in (0, c):
        for q in (0, b):
            for z in (0, mask):
                d1 = d ^ z ^ q ^ diff
                for j, v in enumerate(cs):
                    t = later(table.get((x, b ^ mask, v, d1), ()), correct[j], bound)
                    if t > bound:
                        return None
                    ends.append(t)
    return (u, *correct, *ends)


@lru_cache(4)
def plans(y, site, bound=2128):
    """Regenerate both common schedules for a given launch."""
    if y not in (0, 1) or site < 39 or bound < 1:
        raise ValueError("Invalid program, site or bound")
    # Truth tables with all eight lower assignments and D initially zero.
    # Flipping D simply complements its whole trace.
    rows = [tuple(w & 255 for w in v[:4]) for v in stream(y, site, bound)]
    masks = (255, 85, 170)
    tables = {m: defaultdict(list) for m in masks}
    for i, v in enumerate(rows):
        for m in masks:
            tables[m][tuple(w & m for w in v)].append(i)
    best = [None, None]
    for i, v in enumerate(rows):
        a, b, c, d = v
        flip = 1 ^ ((b ^ (b >> 1)) & 1)
        limit = bound if best[flip] is None else best[flip][0]
        if i >= limit:
            continue
        for swap in (0, 1):
            q = b ^ (255*swap)
            r = a ^ 255, b, c ^ q, d ^ q ^ 255
            date = later(tables[255].get(r, ()), i, bound)
            if date >= limit:
                continue
            for sign in (0, 1):
                tails = []
                for m in (a ^ 255, a):
                    u = tail(tables[m], v, r, date, m, sign, limit)
                    if u is None:
                        break
                    tails.append(u)
                if len(tails) == 2:
                    key = max(max(t) for t in tails), i, date, swap, sign
                    if best[flip] is None or key < best[flip][:-1]:
                        best[flip] = (*key, Plan(i, date, a & 1, b & 1, swap, sign, tuple(tails)))
    if None in best:
        raise ValueError("No shared schedule for both flip classes in the specified window")
    return tuple(u[-1] for u in best)


@dataclass(frozen=True)
class Station:
    y: int
    site: int
    plan: Plan
    modes: tuple
    period: int = 0

    @property
    def flight(self):
        return (self.site-39)//2

    def dates(self, a):
        return tuple(self.flight+t for t in self.plan.dates(a, self.modes[a]))

    def state(self, x):
        return bits(x >> self.site, 4)

    def run(self, x, t):
        return direct(x, self.site+5, t)

    def install(self, data):
        if len(data) != 4 or any(b not in (0, 1) for b in data):
            raise ValueError("Use a four-bit register in ABCD order")
        x = program(self.y, 1)
        for j, bit in enumerate(data):
            old = self.state(self.run(x, self.flight+self.plan.load))[j]
            x |= (old ^ bit) << (self.site+j)
        return x

    def next(self, data):
        return update(data, self.modes[data[0]])

    @property
    def target(self):
        return 0, 1, self.plan.swap, 1-self.plan.swap

    @property
    def loop(self):
        v = self.target
        for i in range(1, 9):
            v = self.next(v)
            if v == self.target:
                return i
        raise AssertionError("No return within eight visits")

    def request(self, k):
        """Schedule a sampled pulse at visit k, or disable with None."""
        if k is None:
            return 0, 0, 0, 0
        if not 0 <= k < self.loop:
            raise ValueError("Visit index must be below the alarm period")
        v = self.target
        for _ in range(self.loop-k):
            v = self.next(v)
        return v


def far(y, extra, flip, modes):
    if (extra < 0 or flip not in (0, 1) or len(modes) != 2 or
            any(not 0 <= m < 32 for m in modes)):
        raise ValueError("Use nonnegative distance, one flip bit and two five-bit modes")
    site = 12840+extra
    return Station(y, site, plans(y, site)[flip], tuple(modes))


@lru_cache(4)
def short(y, exponent):
    """Determine both five-bit modes by stepping the actual row."""
    exponent, b = short_balance(y, exponent)
    p = plans(y, b.site, 4096)[b.mode & 1]
    prefix = direct(program(y, 1), b.site, b.flight+p.load)
    period = 1 << exponent
    modes = []
    for a in range(2):
        u, v, w = (direct(prefix | ((a+i) << b.site), b.site+4, period) >> b.site
                   for i in (0, 2, 4))
        m = ((u >> 2 & 1) | ((u ^ v) >> 2 & 1) << 1 | (u >> 3) << 2 |
             ((u ^ v) >> 3) << 3 | ((u ^ w) >> 3) << 4)
        if [update(bits(a+i, 4), m) for i in (0, 2, 4)] != [bits(i, 4) for i in (u, v, w)]:
            raise AssertionError(("short mode", y, exponent, a))
        modes.append(m)
    return Station(y, b.site, p, tuple(modes), period)


@dataclass(frozen=True)
class Visit:
    load: tuple
    route: tuple
    read: tuple
    correct: tuple
    finish: tuple
    response: int

    @property
    def pulse(self):
        return self.route == (1, 1, 1, 1)


def operation(s, x, compare=True):
    l = s.run(x, s.flight+s.plan.load)
    load = s.state(l)
    i, j, u, y, f = s.dates(load[0])
    r = s.run(l, j-i)
    a = s.run(r, u-j)
    b = s.run(a, y-u)
    w = s.run(b, f-y)
    response = (push(r) ^ r) >> (s.site+4) & 1
    route, read, correct, finish = map(s.state, (r, a, b, w))
    if (route != s.plan.select(load) or read != s.plan.merge(route) or
            correct != (*read[:2], finish[2], read[3]) or finish != s.next(load)
            or response != route[2] | route[3]):
        raise AssertionError(("write", s, load, route, read, correct, finish))
    if compare:
        alt = s.run(r ^ (1 << (s.site+2)), u-j)
        if s.state(alt) != (*read[:2], 1-read[2], 1-read[3]):
            raise AssertionError(("edited C", s))
    return Visit(load, route, read, correct, finish, response)


def visits(s, x, count):
    if count < 1 or not s.period:
        raise ValueError("Use a positive count and a complete short return")
    out = []
    for k in range(count):
        event = operation(s, x)
        if out and out[-1].finish != event.load:
            raise AssertionError(("reload", k))
        out.append(event)
        if k+1 < count:
            x = s.run(x, s.period)
    return tuple(out)


def check_native(s, x, event):
    if not EXE.is_file():
        raise RuntimeError("Build orbit_fast first")
    row = Row(bin(x)[2:], 1-x.bit_length())
    times = s.dates(event.load[0])
    queries = [(t, t-s.site-4, 5) for t in (*times[:2], times[1]+1, *times[2:])]
    name, windows = sample(row, queries)
    values = [bits(int(w, 2), 5) for w in windows]
    if (tuple(v[:4] for v in (values[:2]+values[3:])) !=
            (event.load, event.route, event.read, event.correct, event.finish) or
            values[2][-1] ^ values[1][-1] != event.response):
        raise AssertionError(("native", name, event, values))
    _, alt = sample(row, queries[3:4], flip=(times[1], times[1]-s.site-2))
    if bits(int(alt[0], 2), 4) != (*event.read[:2], 1-event.read[2], 1-event.read[3]):
        raise AssertionError(("native C edit", alt))
    return name


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--y", type=int, choices=(0, 1), default=1)
    parser.add_argument("--exponent", type=int, default=18)
    parser.add_argument("--visits", type=int, default=9)
    parser.add_argument("--pulse", type=int, default=1)
    parser.add_argument("--off", action="store_true")
    parser.add_argument("--native", action="store_true")
    opts = parser.parse_args()
    s = short(opts.y, opts.exponent)
    x = s.install(s.request(opts.pulse))
    if opts.off:
        x ^= 1 << (s.site+1)
    events = visits(s, x, opts.visits)
    print(f"row={x:#x} site={s.site} P={s.period} loop={s.loop} modes={s.modes}")
    for a in (0, 1):
        print(f"A={a} dates={s.dates(a)}")
    print("visit load route read correct finish pulse")
    for k, v in enumerate(events):
        print(k, *(text(t) for t in (v.load, v.route, v.read, v.correct, v.finish)), int(v.pulse))
    if opts.native:
        print("first visit checked with", check_native(s, x, events[0]))


if __name__ == "__main__":
    main()
