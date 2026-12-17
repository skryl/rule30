"""A five-instruction two-counter machine with one physical visit per instruction."""

import argparse
from dataclasses import dataclass
from enum import IntEnum
from functools import cached_property

from research.compass_growth.overview.compass_growth import base_index, capacity, distances, input_word
from research.compass.tally.compass_tally import calibration, evolve
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row


class PC(IntEnum):
    testX = 0
    putY = 1
    testY = 2
    putX = 3
    grow = 4


@dataclass(frozen=True)
class Config:
    pc: PC
    x: int
    y: int

    def __post_init__(self):
        if not isinstance(self.pc, PC) or min(self.x, self.y) < 0:
            raise ValueError("need an instruction label and nonnegative registers")

    @property
    def mass(self):
        return self.x+self.y+int(self.pc not in (PC.testX, PC.testY))

    @property
    def bits(self):
        return f"{self.pc:03b}"[::-1]+input_word(self.x, self.y)


def step(c):
    """Independent source semantics. Exactly one ordinary instruction."""
    x, y = c.x, c.y
    if c.pc == PC.testX:
        return Config(PC.putY, x-1, y) if x else Config(PC.testY, x, y)
    if c.pc == PC.putY:
        return Config(PC.testX, x, y+1)
    if c.pc == PC.testY:
        return Config(PC.putX, x, y-1) if y else Config(PC.grow, x, y)
    if c.pc == PC.putX:
        return Config(PC.testY, x+1, y)
    return Config(PC.testX, x+1, y)


@dataclass(frozen=True)
class Slot:
    level: int
    phase: int
    age: int

    @property
    def tap(self):
        return self.level+int(self.phase == 2)


@dataclass(frozen=True)
class Layout:
    n: int

    def __post_init__(self):
        if self.n < 0:
            raise ValueError("negative mass")

    @cached_property
    def index(self):
        return base_index(2*self.n)

    def period(self, j):
        return 1 << (self.index+4*j)

    def finish(self, j):
        return capacity(self.index+4*j)+1

    def start(self, j):
        return self.finish(j)-2*(self.n+j)

    def ray(self, j):
        return self.n-distances(self.index+4*j+1)[-1]

    def aux(self, j):
        return self.n-distances(self.index+4*j+2)[-1]

    def precision(self, level):
        return self.index+4*level+6

    def time(self, p):
        # Phase 2 uses the next level's tap. Phase 0 is the INC entry.
        return (p.phase or 2)*self.period(p.tap)+p.age

    def report(self, p):
        j, s = p.tap, p.age
        if (p.level < 0 or p.phase not in (0, 2, 31, 32) or
                not self.start(j) <= s <= self.finish(j)):
            raise ValueError("invalid instruction slot")
        a, b = (self.finish(j)-s)//2, (s-self.start(j))//2
        mid = (s-self.start(j)) % 2
        if p.phase == 0:
            if j or mid or not a:
                raise ValueError("invalid extra INC entry")
            return Config(PC.grow, a-1, b)
        if p.phase == 2:
            if s != self.finish(j):
                raise ValueError("invalid extra INC")
            return Config(PC.grow, b-1, 0)
        if p.phase == 31:
            return Config(PC.putY if mid else PC.testX, a, b)
        return Config(PC.putX if mid else PC.testY, b, a)

    def next(self, p):
        j = p.level
        if p.phase == 0:
            return Slot(0, 31, p.age)
        if p.phase == 2:
            return Slot(j+1, 31, self.start(j+1))
        if p.age != self.finish(j):
            return Slot(j, p.phase, p.age+1)
        if p.phase == 31:
            return Slot(j, 32, self.start(j))
        return Slot(j, 2, self.finish(j+1))

    def encode(self, p, backend="auto"):
        self.report(p)
        t = self.time(p)
        _, (bits,) = sample(Row("1"), [(t, -t, 2*t+1)], backend)
        return Row(bits, self.n-2*t)


def initial(c):
    d = Layout(c.mass)
    s = d.start(0)
    if c.pc == PC.grow:
        return d, Slot(0, 0, s+2*c.y)
    if c.pc in (PC.testX, PC.putY):
        return d, Slot(0, 31, s+2*c.y+int(c.pc == PC.putY))
    return d, Slot(0, 32, s+2*c.x+int(c.pc == PC.putX))


def decode(row, width):
    """Recover the layout, slot and registers without the elapsed time or tap index."""
    if width < 11:
        raise ValueError("insufficient phase precision")
    taps = distances(width)
    n = cone(row, 0, taps[-1]+1).rfind("1")
    if n < 0 or 2*n > (taps[-6]-3)//2:
        raise ValueError("no admissible mass in the observation")
    d = Layout(n)
    t = 0
    for i, distance in enumerate(taps):
        t |= (row[n-distance] ^ calibration("1", distance, t)) << i
    j = 0
    while t >= 48*d.period(j):
        j += 1
    if width < d.precision(j):
        raise ValueError("missing phase digits")
    p = d.period(j)
    if t < 31*p:
        v = Slot(0, 0, t-2*p)
    elif t < 32*p:
        v = Slot(j, 31, t-31*p)
    elif t <= 32*p+d.finish(j):
        v = Slot(j, 32, t-32*p)
    else:
        v = Slot(j, 2, t-32*p)
    return d, v, d.report(v)


@dataclass(frozen=True)
class Observation:
    ray: int
    old: int
    aux: int
    flag: int
    written: int
    delay: int
    next_tap: int
    config: Config
    next_pc: PC


def label(d, tap, row):
    """Three literal rays suffice for the current instruction label."""
    mid = row[d.n-1] ^ (d.finish(tap) % 2)
    if row[d.ray(tap)]:
        return PC.putY if mid else PC.testX
    if row[d.aux(tap)]:
        return PC.grow
    return PC.putX if mid else PC.testY


def observe(d, tap, row, later):
    """Use the current tap index and raw moving windows at consecutive ticks."""
    r = d.ray(tap)
    old, aux, flag, new = row[r], row[d.aux(tap)], row[r+2], later[r]
    if new != old ^ flag:
        raise AssertionError(("write", tap, old, flag, new))
    extra = not old and aux
    j = tap+int(not old and not aux and new)
    if old ^ new:
        if old or extra:
            delay = (1 if old else 29)*d.period(tap)+d.start(tap)-d.finish(tap)
        else:
            delay = d.finish(tap+1)-d.finish(tap)
    else:
        delay = 29*d.period(tap) if extra else 1

    # The first 1 above the selected tap is the moving marker.
    w = r+1+cone(row, r+1, d.n+1).find("1")
    if w <= r or not row[w+1] or (d.n-w) % 2:
        raise AssertionError(("marker", tap, w))
    age = (d.n-w)//2
    sender = (d.finish(tap)-age)//2
    got = (age-d.start(tap))//2
    mid = (age-d.start(tap)) % 2
    if extra:
        c = Config(PC.grow, got-1, 0) if flag else Config(PC.grow, sender-1, got)
    elif old:
        c = Config(PC.putY if mid else PC.testX, sender, got)
    else:
        c = Config(PC.putX if mid else PC.testY, got, sender)
    if label(d, tap, row) != c.pc:
        raise AssertionError(("literal label", tap, c))
    if c.pc == PC.testX:
        if flag != (c.x == 0):
            raise AssertionError(("X zero", c, flag))
        pc = PC.putY if new else PC.testY
    elif c.pc == PC.testY:
        if flag != (c.y == 0):
            raise AssertionError(("Y zero", c, flag))
        pc = PC.grow if new else PC.putX
    else:
        pc = PC.testY if c.pc == PC.putX else PC.testX
    return Observation(r, old, aux, flag, new, delay, j, c, pc)


@dataclass(frozen=True)
class Event:
    tick: int
    slot: Slot
    read: Observation


def _feed(d, level, row):
    """Erase the two copies of a Y-zero marker and check the lower write."""
    lo = d.ray(level+1)
    tip = d.n-2*d.finish(level)
    word = cone(row, lo, tip+2)
    if word != "0"*(tip-lo)+"11":
        raise AssertionError(("gap", level, word))
    initial = int(word[::-1], 2)
    cleared = initial & ~(3 << (tip-lo))
    dt = d.finish(level+1)-d.finish(level)+1
    if not evolve(initial, dt) & 1 or evolve(cleared, dt) & 1:
        raise AssertionError(("lower write", level))


def replay(c, rounds=1, backend="auto"):
    """Sample one uninterrupted orbit and compare the two decoders and source."""
    if rounds < 1:
        raise ValueError("need at least one round")
    d, p = initial(c)
    seed = d.encode(p, backend)
    start = d.time(p)
    jobs, windows = [], []
    while True:
        tick = d.time(p)-start
        w = d.precision(p.level)
        r = distances(w)[-1]
        jobs.append((p, tick, w, r))
        windows.extend((t, t-r, 2*r+1) for t in (tick, tick+1))
        if p.level == rounds:
            break
        p = d.next(p)
    used, raw = sample(seed, windows, backend)
    log = []
    tap = 0
    for i, (v, tick, w, r) in enumerate(jobs):
        row, later = (Row(bits, -r) for bits in raw[2*i:2*i+2])
        e = observe(d, tap, row, later)
        if decode(row, w) != (d, v, c) or e.config != c or e.next_pc != step(c).pc:
            raise AssertionError(("instruction", tick, v, e, c))
        if e.delay != d.time(d.next(v))-d.time(v) or e.next_tap != d.next(v).tap:
            raise AssertionError(("clock", tick, v, e))
        if c.pc == PC.testY and not c.y:
            _feed(d, v.level, row)
        if log and log[-1].read.config.pc == PC.grow and log[-1].slot.phase == 2:
            if log[-1].read.ray != e.ray or log[-1].read.written != e.old:
                raise AssertionError(("handoff", tick, v, e))
        log.append(Event(tick, v, e))
        tap, c = e.next_tap, step(c)
    return used, log


def redirect(x, y, level=0, backend="auto"):
    """Flip one completed X-zero write and follow the whole next leg."""
    if level < 0:
        raise ValueError("negative level")
    d, p = initial(Config(PC.testX, x, y))
    seed = d.encode(p, backend)
    origin = d.time(p)
    t = 31*d.period(level)+d.finish(level)-origin
    u = 32*d.period(level)+d.start(level)-origin
    r = d.ray(level)
    lo = d.aux(level)
    n = d.n+level
    edit = (t+1, t+1+r)
    windows = [(t+1, t+1+r, 1)]+[(i, i+lo, d.n-lo+1) for i in range(u, u+2*n+2)]
    runs = []
    for change in (None, edit):
        name, raw = sample(seed, windows, backend, flip=change)
        if raw[0] != "0":
            raise AssertionError(("X-zero write", raw[0]))
        rows = [Row(bits, lo) for bits in raw[1:]]
        c = Config(PC.testX, n, 0) if change else Config(PC.testY, 0, n)
        leg = []
        for i, (a, b) in enumerate(zip(rows, rows[1:])):
            e = observe(d, level, a, b)
            if e.config != c or e.next_pc != step(c).pc:
                raise AssertionError(("redirect", change, i, e, c))
            if i < 2*n and (e.delay != 1 or e.next_tap != level):
                raise AssertionError(("redirect delay", i, e))
            leg.append(e)
            c = step(c)
        runs.append(leg)
    return name, edit, u, tuple(runs)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--pc", choices=tuple(PC.__members__), default="testX")
    parser.add_argument("--rounds", type=int, default=1)
    parser.add_argument("--redirect", type=int, metavar="LEVEL")
    parser.add_argument("--backend", choices=("auto", "python", "scalar", "avx2", "avx512"),
                        default="auto")
    args = parser.parse_args()
    if args.redirect is not None:
        if args.pc != "testX":
            parser.error("--redirect starts at testX")
        method, edit, u, pair = redirect(args.x, args.y, args.redirect, args.backend)
        print(method, "edit", edit, "next entry", u)
        for i, leg in enumerate(pair):
            print("edited" if i else "ordinary",
                  [(e.config.pc.name, e.config.x, e.config.y) for e in leg])
    else:
        method, events = replay(Config(PC[args.pc], args.x, args.y), args.rounds, args.backend)
        print(method, len(events), "instructions")
        print("    tick  tap     PC     X     Y    ray   old  aux  flag  write   delay")
        for event in events:
            e = event.read
            c = e.config
            print(f"{event.tick:8d} {event.slot.tap:4d} {c.pc.name:>6s} {c.x:5d} {c.y:5d}"
                  f" {e.ray:6d} {e.old:5d} {e.aux:4d} {e.flag:5d} {e.written:6d} {e.delay:7d}")
