"""Transfers in both directions and single-unit growth on a nested Rule 30 scan."""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.compass.tally.compass_tally import calibration
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row
from research.watch_head.contact.watch_head_contact import Source


@lru_cache(maxsize=128)
def distances(width):
    return Source().distances(width)


def capacity(index):
    return (distances(index+1)[index]-3)//2


@lru_cache(maxsize=128)
def base_index(total):
    """The first sufficient index from five. D(i)>i guarantees termination."""
    if total < 0:
        raise ValueError("negative total")
    return next(i for i in range(5, 2*total+6) if capacity(i) >= total)


@dataclass(frozen=True)
class Point:
    level: int
    out: bool
    age: int

    @property
    def control(self):
        return self.level if self.out else self.level+1


@dataclass(frozen=True)
class Layout:
    total: int

    def __post_init__(self):
        if self.total < 0:
            raise ValueError("negative total")

    @property
    def index(self):
        return base_index(self.total)

    @property
    def start(self):
        return capacity(self.index)-self.total+1

    def finish(self, level):
        return capacity(self.index+level)+1

    def amount(self, level):
        return self.finish(level)-self.start

    def ray(self, level):
        return self.total-distances(self.index+level+1)[-1]

    def precision(self, level):
        return self.index+level+3

    def time(self, p):
        return ((3 if p.out else 4) << (self.index+p.level))+p.age

    def balances(self, p):
        if p.level < 0 or not self.start <= p.age <= self.finish(p.control):
            raise ValueError("invalid command")
        sender = max(0, self.finish(p.level)-p.age)
        receiver = p.age-self.start
        return (sender, receiver) if p.out else (receiver, sender)

    def next(self, p):
        if p.age == self.finish(p.control):
            return Point(p.control, not p.out, self.start)
        return Point(p.level, p.out, p.age+1)

    def encode(self, p, backend="auto"):
        self.balances(p)
        t = self.time(p)
        _, (bits,) = sample(Row("1"), [(t, -t, 2*t+1)], backend)
        return Row(bits, self.total-2*t)


def initial(x, y):
    if min(x, y) < 0:
        raise ValueError("negative balance")
    d = Layout(x+y)
    return d, Point(0, True, d.start+y)


def input_word(x, y):
    """Two low-first binary amounts. Each bit of X has a leading 1."""
    initial(x, y)
    return "".join("1"+bit for bit in f"{x:b}"[::-1])+"0"+f"{y:b}"[::-1]


def decode(row, width):
    """Read one moving snapshot, with width at least index + level + 3."""
    if width < 8:
        raise ValueError("need at least eight phase bits")
    taps = distances(width)
    radius = taps[-1]
    total = cone(row, 0, radius+1).rfind("1")
    if total < 0:
        raise ValueError("no right edge in the observation")
    if total > (taps[-3]-3)//2:
        raise ValueError("insufficient capacity for this right edge")
    t = 0
    for i, distance in enumerate(taps):
        t |= (row[total-distance] ^ calibration("1", distance, t)) << i
    d = Layout(total)
    level = t.bit_length()-d.index-2
    if level < 0:
        raise ValueError("invalid phase")
    # The leading two bits of T are 11 on the outward leg, 10 on return.
    out = t >= 3 << (d.index+level)
    if not out:
        level -= 1
    if level < 0 or width < d.precision(level):
        raise ValueError("incomplete phase")
    p = Point(level, out, t-((3 if out else 4) << (d.index+level)))
    d.balances(p)
    return d, p


@dataclass(frozen=True)
class Visit:
    tick: int
    point: Point
    x: int
    y: int
    ray: int
    direction: int
    close: int
    written: int

    @property
    def action(self):
        if self.close:
            return "turn" if self.point.out else "advance"
        if self.point.out:
            return "X to Y"
        return "Y to X" if self.y else "grow X"


def _check_gate(d, p, level, before, after):
    r = d.ray(level)
    old, flag, new = before[r], before[r+2], after[r]
    if (old, flag, new) != (p.out, p.age == d.finish(level), old ^ flag):
        raise AssertionError(("gate", p, level, old, flag, new))
    if not flag and after[r-1] != before[r-1] ^ old:
        raise AssertionError(("adjacent XOR", p, level))
    return r, old, flag, new


def replay(x, y, rounds=3, backend="auto"):
    """Check every command on one orbit, through the following outbound entry."""
    if rounds < 1:
        raise ValueError("need at least one round")
    d, p = initial(x, y)
    row = d.encode(p, backend)
    start = d.time(p)
    jobs, windows = [], []
    while True:
        tick = d.time(p)-start
        width = d.precision(p.level)
        radius = distances(width)[-1]
        jobs.append((tick, p, width, radius))
        windows.extend((t, t-radius, 2*radius+1) for t in (tick, tick+1))
        if p.level == rounds:
            break
        p = d.next(p)
    used, raw = sample(row, windows, backend)
    visits = []
    pending = None
    for i, (tick, p, width, radius) in enumerate(jobs):
        a, b = (Row(bits, -radius) for bits in raw[2*i:2*i+2])
        if decode(a, width) != (d, p):
            raise AssertionError(("decoder", tick, p))
        if d.balances(p) != (x, y):
            raise AssertionError(("update", tick, p, x, y))
        tip = d.total-2*p.age
        stop = d.ray(p.level if p.out else p.level+2)
        if cone(a, stop, tip+2) != "1"+"0"*(tip-stop-1)+"11":
            raise AssertionError(("scan", tick, p))
        if pending is not None:
            ray, bit = pending
            if ray != d.ray(p.level) or a[ray] != bit:
                raise AssertionError(("handoff", tick, p))
        # At the final Y test both the sender and growth gates are live.
        if not p.out and p.age <= d.finish(p.level):
            _check_gate(d, p, p.level, a, b)
        visit = Visit(tick, p, x, y, *_check_gate(d, p, p.control, a, b))
        visits.append(visit)
        pending = (visit.ray, visit.written) if visit.close else None
        if not visit.close:
            if p.out:
                x, y = x-1, y+1
            elif y:
                x, y = x+1, y-1
            else:
                x += 1
    return used, visits


def _turn(x, y, turn):
    if turn < 0:
        raise ValueError("negative turn")
    d, start = initial(x, y)
    p = Point(turn//2, turn % 2 == 0, d.finish((turn+1)//2))
    return d, start, p, d.time(p)-d.time(start)


@dataclass(frozen=True)
class Handoff:
    edit: tuple
    entry: int
    ray: int
    old: int
    new: int
    stop: int | None


def handoff(x, y, turn, backend="auto"):
    """Flip the direction write. Compare the next read and moving scan."""
    d, start, p, t = _turn(x, y, turn)
    row = d.encode(start, backend)
    r = d.ray(p.control)
    q = d.next(p)
    entry = d.time(q)-d.time(start)
    flip = (t+1, t+1+r)
    tip = d.total-2*d.start
    target = tip-r
    limit = tip-d.ray(q.level if q.out else q.level+2)
    windows = [(t+1, t+1+r, 1), (entry, entry+r-1, 2), (entry+1, entry+r, 1)]
    scans = [(entry+i, entry+tip-i-1, 2) for i in range(limit//2+1)]
    windows = sorted(windows+scans)
    results = []
    for edit in (None, flip):
        used, raw = sample(row, windows, backend, flip=edit)
        cells = dict(zip(windows, raw))
        old = int(cells[t+1, t+1+r, 1])
        near, new = map(int, cells[entry, entry+r-1, 2])
        if old == p.out or new != (old ^ (edit is not None)):
            raise AssertionError(("reread", p, edit, old, new))
        if d.amount(q.level) and int(cells[entry+1, entry+r, 1]) != near ^ new:
            raise AssertionError(("reread XOR", p, edit))
        stop = next((2*i+int(cells[w][1]) for i, w in enumerate(scans)
                     if cells[w] != "01"), None)
        if (edit is None and stop != limit or (stop == target) != bool(new)
                or stop is not None and stop < target):
            raise AssertionError(("stop", p, edit, stop, target, limit))
        results.append(Handoff(flip, entry, r, old, new, stop))
    return used, tuple(results)


def suppress(x, y, turn, backend="auto"):
    """Raise one low flag two ticks early, before the indicated turn."""
    d, start, p, t = _turn(x, y, turn)
    if p.age-d.start < 2 or t < 2:
        raise ValueError("turn needs two preceding tests")
    row = d.encode(start, backend)
    r = d.ray(p.control)
    flip = (t-2, t+r)
    windows = [(t-2, t-2+r+2, 1), (t, t+r, 3), (t+1, t+1+r, 1)]
    trials = []
    for edit in (None, flip):
        used, (initial_flag, decision, new) = sample(row, windows, backend, flip=edit)
        if (initial_flag != "0" or int(decision[0]) != p.out
                or int(decision[2]) != (edit is None)
                or int(new) != (p.out ^ (edit is None))):
            raise AssertionError(("suppression", p, edit, decision, new))
        trials.append((decision, new))
    return used, flip, tuple(trials)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--rounds", type=int, default=3)
    parser.add_argument("--backend", choices=("auto", "python", "scalar", "avx2", "avx512"),
                        default="auto")
    intervention = parser.add_mutually_exclusive_group()
    intervention.add_argument("--flip", type=int, help="toggle completed write at turn N")
    intervention.add_argument("--suppress", type=int, help="raise the flag two ticks early at turn N")
    args = parser.parse_args()
    if args.flip is not None:
        name, pair = handoff(args.x, args.y, args.flip, args.backend)
        print(name, "ordinary", pair[0])
        print(name, "edited  ", pair[1])
    elif args.suppress is not None:
        print(*suppress(args.x, args.y, args.suppress, args.backend))
    else:
        name, visits = replay(args.x, args.y, args.rounds, args.backend)
        print(name, len(visits), "decisions")
        print("    tick level     X     Y   action    ray  dir  close  write")
        for v in visits:
            print(f"{v.tick:8d} {v.point.level:5d} {v.x:5d} {v.y:5d}   {v.action:7s}"
                  f"{v.ray:5d} {v.direction:4d} {v.close:6d} {v.written:6d}")
