"""Two transfers at each scale, with a physical selector and a retained input pair."""

import argparse
from dataclasses import dataclass
from functools import cached_property, lru_cache

from research.compass_growth.overview.compass_growth import Point, input_word
from research.compass.tally.compass_tally import evolve, period
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row
from research.watch_head.contact.watch_head_contact import Source


@dataclass(frozen=True)
class Visit:
    level: int
    out: bool
    second: bool
    age: int

    @property
    def point(self):
        return Point(self.level, self.out, self.age)

    @property
    def control(self):
        return self.level+int(self.second and not self.out)

    @property
    def phase(self):
        return 5+int(not self.out)+2*int(self.second)


@lru_cache(maxsize=512)
def distance(header, i):
    return Source(header, period(len(header)-2)).distances(i+1)[-1]


@dataclass(frozen=True)
class Layout:
    x: int
    y: int

    def __post_init__(self):
        if min(self.x, self.y) < 0:
            raise ValueError("negative initial amount")

    @cached_property
    def data(self):
        return input_word(self.x, self.y)

    @cached_property
    def header(self):
        return "1"+self.data+"1"

    @cached_property
    def index(self):
        n = self.x+self.y
        return next(i for i in range(4, 2*n+5) if distance(self.header, i) >= 2*n+3)

    @cached_property
    def start(self):
        return self.finish(0)-(self.x+self.y)

    @property
    def opening(self):
        return Visit(0, True, False, self.start+self.y)

    def ray(self, level):
        return -distance(self.header, self.index+level)

    def finish(self, level):
        return (-self.ray(level)-1)//2

    def amount(self, level):
        return self.finish(level)-self.start

    def gain(self, level):
        return self.finish(level+1)-self.finish(level)

    def spacing(self, level):
        return period(len(self.data)) << (self.index+level)

    def time(self, v):
        return v.phase*self.spacing(v.level)+v.age

    def balances(self, v):
        if v.level < 0 or not self.start <= v.age <= self.finish(v.control):
            raise ValueError("invalid visit")
        a = max(0, self.finish(v.level)-v.age)
        b = v.age-self.start
        return (a, b) if v.out else (b, a)

    def next(self, v):
        if v.age < self.finish(v.control):
            return Visit(v.level, v.out, v.second, v.age+1)
        if v.out:
            return Visit(v.level, False, v.second, self.start)
        return Visit(v.control, True, not v.second, self.start)

    def encode(self, backend="auto"):
        t = self.time(self.opening)
        _, (bits,) = sample(Row(self.header), [(t, -t, 2*t+len(self.header))], backend)
        return Row(bits, -2*t)


def retrieve(row, width, time):
    """Return the literal pair visible at the next header reset."""
    p = period(width)
    word = int(cone(row, 0, width+2)[::-1], 2)
    return f"{evolve(word, p-time%p):0{width+2}b}"[::-1][1:-1]


def operands(data):
    i = 0
    while i < len(data) and data[i] == "1":
        i += 2
    if not 0 < i < len(data)-1:
        raise ValueError("missing input delimiter or operand")
    x, y = int(data[1:i:2][::-1], 2), int(data[i+1:][::-1], 2)
    if input_word(x, y) != data:
        raise ValueError("noncanonical pair")
    return x, y


def decode(row, radius):
    """Use one moving row in [-radius, radius]. Both ends must be included."""
    if radius < 1:
        raise ValueError("need a positive radius")
    band = cone(row, -radius, radius+1)
    span = radius-band.find("1")
    width = band.rfind("1")-radius-1
    t = span//2
    if span % 2 or width < 4 or width >= t.bit_length():
        raise ValueError("incomplete footprint")
    d = Layout(*operands(retrieve(row, width, t)))
    j = (t//(5*d.spacing(0))).bit_length()-1
    if j < 0:
        raise ValueError("precedes first launch")
    phase = min(8, t//d.spacing(j))
    v = Visit(j, phase % 2 == 1, phase >= 7, t-phase*d.spacing(j))
    d.balances(v)
    return d, v


@dataclass(frozen=True)
class Decision:
    point: Point
    control: int
    ray: int
    flag: int
    written: int
    delay: int
    after: Point

    @property
    def action(self):
        if self.flag:
            if self.point.out:
                return "turn"
            return "repeat" if self.point.level == self.control else "advance"
        return "transfer" if self.point.out else "return"


def decide(d, p, row, later):
    """Use only the current level, direction, age and literal sites."""
    k = p.level if p.out or row[d.ray(p.level+1)] else p.level+1
    r = d.ray(k)
    old, flag, new = row[r], row[r+2], later[r]
    if old != p.out or new != old ^ flag:
        raise AssertionError(("direction", p, r, old, flag, new))
    delay = d.spacing(k)+d.start-p.age if flag else 1
    after = Point(k if flag else p.level, bool(new), d.start if flag else p.age+1)
    return Decision(p, k, r, flag, new, delay, after)


@dataclass(frozen=True)
class Event:
    tick: int
    visit: Visit
    x: int
    y: int
    decision: Decision

    @property
    def action(self):
        a = self.decision.action
        return "grow" if a == "return" and not self.y else a


def _window(t, lo, hi):
    return t, t+lo, hi-lo+1


def _observe(seed, windows, backend, flip=None):
    keys = sorted(set(windows))
    name, raw = sample(seed, keys, backend, flip=flip)
    return name, {w: Row(bits, w[1]-w[0]) for w, bits in zip(keys, raw)}


def _marker(d, j, before):
    """Check the writes from a complete marker and after erasing both copies."""
    w, r, s = -2*d.finish(j), d.ray(j+1), d.ray(j)
    if cone(before, r, w+2) != "1"+"0"*(w-r-1)+"11":
        raise AssertionError(("first path", j))
    word = int(cone(before, r, w+2)[::-1], 2)
    erased = word & ~(3 << (w-r))
    for v, bit in ((word, 1), (erased, 0)):
        old = evolve(v, 1) >> (s-r) & 1
        new = evolve(v, d.gain(j)+1) & 1
        if (old, new) != (bit, 1-bit):
            raise AssertionError(("marker", j, bit, old, new))


def _stop(row, tip, lower):
    return lower+cone(row, lower, tip).rfind("1")


def replay(x, y, rounds=2, backend="auto"):
    """Verify all visits, endpoints, raw header returns and both choices on one run."""
    if rounds < 1:
        raise ValueError("need a positive level count")
    d = Layout(x, y)
    seed = d.encode(backend)
    v = d.opening
    start = d.time(v)
    k = len(d.data)
    jobs, windows = [], []
    while True:
        t = d.time(v)-start
        u = t+period(k)-d.time(v)%period(k)
        before = _window(t, -2*d.time(v)-1, k+2)
        later = _window(t+1, d.ray(v.level+1)-1, k+1)
        header = _window(u, 0, k+1)
        jobs.append((v, t, before, later, header))
        windows.extend((before, later, header))
        if v.level == rounds:
            break
        v = d.next(v)
    used, rows = _observe(seed, windows, backend)
    log, pending = [], None
    first = {}
    for v, t, a, b, h in jobs:
        raw = rows[a]
        now = d.time(v)
        if raw.data[:2] != "01" or raw.data[-2:] != "10":
            raise AssertionError(("endpoints", t))
        if decode(raw, max(2*now, k+1)) != (d, v) or rows[h].data != d.header:
            raise AssertionError(("archive", t))
        if d.balances(v) != (x, y):
            raise AssertionError(("balances", t, v, x, y))
        if pending and raw[pending.ray] != pending.written:
            raise AssertionError(("reuse", t, pending))
        pending = decide(d, v.point, raw, rows[b])
        if (pending.control, pending.after, now+pending.delay) != (
                v.control, d.next(v).point, d.time(d.next(v))):
            raise AssertionError(("observer", t, v, pending))
        if not v.out and v.age == d.finish(v.level):
            j = v.level
            lo = d.ray(j+3)
            r = d.ray(j+1)
            stop = _stop(raw, -2*v.age, lo)
            if stop != (lo if v.second else r):
                raise AssertionError(("scan", j, stop))
            if not v.second:
                _marker(d, j, raw)
                first[j] = raw
            elif cone(first[j], r+1, k+2) != cone(raw, r+1, k+2):
                raise AssertionError(("upper rays", j))
        event = Event(t, v, x, y, pending)
        log.append(event)
        if not pending.flag:
            if v.out:
                x, y = x-1, y+1
            else:
                x, y = x+1, max(0, y-1)
    return used, log


@dataclass(frozen=True)
class Probe:
    tick: int
    ray: int
    edit: tuple
    bit: int
    stop: int
    adjacent_toggle: int
    decision: Decision


def flip(x, y, level=0, backend="auto"):
    """Flip only the first completed lower write, then inspect the second choice."""
    if level < 0:
        raise ValueError("negative level")
    d = Layout(x, y)
    seed = d.encode(backend)
    s = d.finish(level)
    first = Visit(level, False, False, s)
    a = d.time(first)-d.time(d.opening)
    b = a+d.spacing(level+1)
    c = a+d.gain(level)+1
    r, lower = d.ray(level+1), d.ray(level+3)
    edit = c, c+r
    k = len(d.data)
    u = b+period(k)-(d.time(d.opening)+b)%period(k)
    windows = [_window(t, lower-1, k+1) for t in (a, c, b, b+1, u)]
    results = []
    for change in (None, edit):
        used, rows = _observe(seed, windows, backend, change)
        before, written, raw, later, reset = (rows[w] for w in windows)
        if written[r] != 0 or raw[r] != int(change is not None):
            raise AssertionError(("selector", change, written[r], raw[r]))
        if cone(raw, r+1, k+2) != cone(before, r+1, k+2) or cone(reset, 0, k+2) != d.header:
            raise AssertionError(("archive after edit", change))
        stop = _stop(raw, -2*s, lower)
        if stop != (r if change else lower):
            raise AssertionError(("edited scan", change, stop))
        pending = decide(d, first.point, raw, later)
        if pending.control != (level if change else level+1):
            raise AssertionError(("edited decision", change, pending))
        toggle = raw[r-1] ^ later[r-1]
        if d.gain(level) and toggle != raw[r]:
            raise AssertionError(("edited XOR", change, toggle))
        results.append(Probe(b, r, edit, raw[r], stop, toggle, pending))
    return used, tuple(results)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--rounds", type=int, default=2)
    parser.add_argument("--flip", type=int, metavar="LEVEL")
    parser.add_argument("--backend", choices=("auto", "python", "scalar", "avx2", "avx512"),
                        default="auto")
    args = parser.parse_args()
    if args.flip is not None:
        name, pair = flip(args.x, args.y, args.flip, args.backend)
        print(name, "ordinary", pair[0])
        print(name, "edited  ", pair[1])
    else:
        name, events = replay(args.x, args.y, args.rounds, args.backend)
        print(name, len(events), "decisions")
        print("    tick level phase     X     Y   action    ray  close  write  delay")
        for e in events:
            a = e.decision
            print(f"{e.tick:8d} {e.visit.level:5d} {e.visit.phase:5d} {e.x:5d} {e.y:5d}   "
                  f"{e.action:8s}{a.ray:5d} {a.flag:6d} {a.written:6d} {a.delay:6d}")
