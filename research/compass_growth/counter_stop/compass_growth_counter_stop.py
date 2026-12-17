"""A stopping two-counter transfer and a stationary 0011 detector."""

import argparse
from dataclasses import dataclass
from functools import cached_property

from research.compass_growth.counter.compass_growth_counter import Layout
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row


PATTERN = 0x85ADE5A420FA313A3BDF23C1CDCCA43CBE7
LEFT = "".join(str(PATTERN >> ((17-j) % 143) & 1) for j in range(143))


@dataclass(frozen=True)
class Config:
    pc: str
    x: int
    y: int


def step(c):
    """Ordinary two-counter semantics, with parity encoded in the nine labels."""
    x, y = c.x, c.y
    if c.pc == "stop":
        return c
    p = int(c.pc[-1])
    label = c.pc[:-1]
    if label == "testX":
        if x:
            return Config(f"putY{1-p}", x-1, y)
        return Config(f"testY{p}", x, y)
    if label == "testY":
        if y:
            return Config(f"putX{1-p}", x, y-1)
        return Config("stop" if p else "testX0", x, y)
    if label == "putY":
        return Config(f"testX{p}", x, y+1)
    if label == "putX":
        return Config(f"testY{p}", x+1, y)
    raise ValueError("unknown PC")


@dataclass(frozen=True)
class Board:
    x: int
    y: int

    def __post_init__(self):
        if min(self.x, self.y) < 0:
            raise ValueError("negative register")

    @cached_property
    def track(self):
        return Layout(self.x+self.y)

    @property
    def p(self):
        return self.track.period(0)

    @property
    def start(self):
        return self.track.start(0)

    @property
    def finish(self):
        return self.track.finish(0)

    @property
    def ray(self):
        return self.track.ray(0)-self.track.n

    @property
    def aux(self):
        return self.track.aux(0)-self.track.n

    @property
    def terminal(self):
        return 13*(self.track.n+1)

    @property
    def alarm(self):
        return 2*self.terminal

    @property
    def epoch(self):
        return 2*(self.y+1)*self.p+self.start+2*self.x

    def encode(self):
        """One finite moving suffix with a period-143 left exterior."""
        depth = -self.aux
        word = evolve(1 << depth, self.epoch)
        payload = f"{word:0{depth+1}b}"[::-1]
        return Row("0000110"+payload, self.terminal-7, LEFT)


def edit(row, site):
    i = site-row.start
    if not 0 <= i < len(row.data):
        raise ValueError("edit outside patch")
    data = row.data[:i]+str(1-row[site])+row.data[i+1:]
    return Row(data, row.start, row.left, row.right)


@dataclass(frozen=True)
class Event:
    tick: int
    config: Config
    old: int
    aux: int
    flag: int
    written: int
    delay: int
    exit: bool


def read(d, t, row, later):
    """PC, registers, exit and delay from live rays only."""
    r = d.ray
    old, aux, flag, new = row[r], row[d.aux], row[r+2], later[r]
    if new != old ^ flag:
        raise AssertionError(("XOR", t, old, flag, new))
    tip = r+1+cone(row, r+1, 1).find("1")
    if tip <= r or not row[tip+1] or tip % 2:
        raise AssertionError(("marker", t, tip))
    age = -tip//2
    a, b = (d.finish-age)//2, (age-d.start)//2
    mid = (age-d.start) % 2
    if old:
        label = "putY" if mid else "testX"
        c = Config(label+str(b % 2 ^ mid), a, b)
    else:
        label = "putX" if mid else "testY"
        c = Config(label+str((1-aux) ^ (a % 2)), b, a)
    if min(a, b) < 0 or (not mid and flag != (a == 0)):
        raise AssertionError(("zero test", t, c))
    stop = not old and not aux and flag
    if not flag or stop:
        delay = 1
    else:
        delay = (3 if old else 1)*d.p+d.start-d.finish
    return Event(t, c, old, aux, flag, new, delay, bool(stop))


@dataclass(frozen=True)
class Replay:
    backend: str
    events: tuple
    ticks: int
    first: int | None
    halt: int | None


def replay(x, y, rounds=2, backend="auto", *, flipped=False):
    """Sample the detector at every tick and the live machine at each instruction."""
    if rounds < 1:
        raise ValueError("need a positive round count")
    d = Board(x, y)
    seed = d.encode()
    if flipped:
        seed = edit(seed, d.terminal)
    jobs = list(range(2*y+1))
    # Both possible continuations are covered before inspecting any samples.
    for j in range(rounds):
        for k in (4*j+1, 4*j+4):
            start = k*d.p-2*x
            jobs.extend(range(start, start+2*d.track.n+1))
    last = max(jobs[-1]+1, d.alarm)
    detector = [(t, -2, 4) for t in range(last+1)]
    probes = {t: (t, t+d.terminal, 1-d.aux) for tick in jobs for t in (tick, tick+1)}
    windows = sorted(detector+list(probes.values()))
    used, raw = sample(seed, windows, backend)
    cells = dict(zip(windows, raw))
    first = next((t for t, j, w in detector if cells[t, j, w] == "0011"), None)
    c = Config("testY1" if flipped else "testY0", x, y)
    events = []
    expected = 0
    for t in jobs:
        if t != expected:
            raise AssertionError(("delay", expected, t))
        a, b = (Row(cells[probes[i]], d.aux) for i in (t, t+1))
        e = read(d, t, a, b)
        if e.config != c or e.exit != (step(c).pc == "stop"):
            raise AssertionError(("source", c, e))
        if not e.old and e.aux != seed[d.terminal]:
            raise AssertionError(("shared selector", t, e.aux))
        events.append(e)
        c = step(c)
        expected = t+e.delay
        if c.pc == "stop":
            break
    halt = expected if c.pc == "stop" else None
    if (first != (d.alarm if halt else None) or
            halt and (halt != 2*y+1 or first <= halt)):
        raise AssertionError(("continuous detector", halt, first))
    return Replay(used, tuple(events), last+1, first, halt)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--rounds", type=int, default=2)
    parser.add_argument("--flip", action="store_true", help="toggle the shared auxiliary bit")
    parser.add_argument("--backend", choices=("auto", "python", "scalar", "avx2", "avx512"),
                        default="auto")
    args = parser.parse_args()
    a = replay(args.x, args.y, args.rounds, args.backend, flipped=args.flip)
    print(a.backend, "halt", a.halt, "first detector hit", a.first,
          "ticks checked", a.ticks)
    print("    tick       PC     X     Y  dir  aux  flag  write  delay")
    for event in a.events:
        c = event.config
        print(f"{event.tick:8d} {c.pc:>8} {c.x:5d} {c.y:5d} {event.old:4d} {event.aux:4d}"
              f" {event.flag:5d} {event.written:6d} {event.delay:6d}")
