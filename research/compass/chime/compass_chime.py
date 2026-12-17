"""Observe Rule 30 command boundaries without decoding the current rank."""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.compass.gray.compass_gray import Words, gate, state
from research.compass.tally.compass_tally import Board, depth, evolve, period
from research.compass.turn.compass_turn import step, top
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row


def phase(n):
    """Compilation only. Sum the highest powers of two dividing 1 through n."""
    if n < 0:
        raise ValueError("negative rank")
    k, scale, total = n, 1, 0
    while k:
        total += ((k+1)//2)*scale
        k //= 2
        scale *= 2
    return n+1+32*total


def encode(u, data="", backend="auto"):
    """Complete patch, unshifted rays. Both tails are zero."""
    q = Board(0, data)
    t = q.P*phase(u.index())+1
    _, (bits,) = sample(Row(q.header), [(t, -t, 2*t+len(q.header))], backend)
    return Row(bits, -2*t)


def decode(row, length):
    """Independent endpoint decoder for a complete finite patch."""
    start = row.start+row.data.index("1")
    raw = int(cone(row, 0, length+2)[::-1], 2)
    data = evolve(raw, 2*period(length)-1)
    header = f"{data:0{length+2}b}"[::-1]
    q = Board(0, header[1:-1])
    if start >= 0 or header != q.header:
        raise ValueError("invalid command row")
    lo, hi = 0, -start//2
    while lo < hi:
        n = (lo+hi)//2
        if 2*(q.P*phase(n)+1) < -start:
            lo = n+1
        else:
            hi = n
    if 2*(q.P*phase(lo)+1) != -start:
        raise ValueError("no command entry at this endpoint")
    return state(lo), q.data


def ray(q, j):
    return -q.distance(j)


def span(j, long):
    return 1+((130+32*j if long else 32) << j)


@lru_cache(maxsize=128)
def offsets(q, j):
    """Choose the same two offsets before either candidate at this address."""
    unit = 2 << j
    base = (1 << j)+1+3*unit
    x = int(q.header[::-1], 2) << q.distance(j+3)
    b = [evolve(x, q.P*(base+unit*k)+1) & 1 for k in range(4)]
    b += [1-v for v in b]
    changes = [b[i] ^ b[i+1] for i in range(4)]
    k, = (i for i, v in enumerate(changes) if changes.count(v) == 1)
    a, z = (k, k+1) if changes[k] else (k+1, k+4)
    if b[a]:
        a, z = a+4, z+4
    return (13-a)*unit*q.P, (13-z)*unit*q.P


class Line:
    """A right-moving suffix that widens on demand. No rank is used after loading."""

    def __init__(self, u, data="", flip=None):
        self.q = Board(0, data)
        self.compiled = self.q.P*phase(u.index())+1
        self.tick = 0
        self.flip = flip  # tick and ray, applied after that tick's measurements
        self.readings = {}
        self.width = 0
        self._cover(flip[1] if flip else 0)

    def _cover(self, r):
        if self.width > 0 and self.width >= -r:
            return
        self.width = max(128, -r, 2*self.width)
        seed = int(self.q.header[::-1], 2) << self.width
        self.initial = evolve(seed, self.compiled)
        self._cache = {0: self.initial}

    def _at(self, t):
        if t not in self._cache:
            start = max(k for k in self._cache if k < t)
            raw = self._cache[start]
            if self.flip and start <= self.flip[0] < t:
                start, raw = self.flip[0], evolve(raw, self.flip[0]-start)
                raw ^= 1 << (self.width+self.flip[1])
            self._cache[t] = evolve(raw, t-start)
        return self._cache[t]

    def bit(self, delay, r):
        self._cover(r)
        t = self.tick+delay
        bit = (self._at(t) >> (self.width+r)) & 1
        self.readings[t, t+r, 1] = str(bit)
        return bit

    def advance(self, tick):
        if tick <= self.tick:
            raise ValueError("nonpositive delay")
        self._cache = {tick: self._at(tick)}
        self.tick = tick

    def verify(self, backend):
        """Recheck every observation on one direct orbit, with the same optional edit."""
        initial = Row(f"{self.initial:0{self.width+len(self.q.header)}b}"[::-1], -self.width)
        edit = (self.flip[0], sum(self.flip)) if self.flip else None
        windows = sorted(self.readings)
        used, bits = sample(initial, windows, backend, flip=edit)
        for window, actual in zip(windows, bits):
            if self.readings[window] != actual:
                raise AssertionError(("orbit", window, actual))
        return used


def scan(line):
    """At time t use only the two head sites -2-t and -3-t."""
    d = 1
    while not (line.bit(d//2, -2-d) ^ int(d % 2 == 0)):
        d += 1
    j = 0
    while line.q.distance(j) < d+2:
        j += 1
    if line.q.distance(j) != d+2:
        raise AssertionError(("stop outside the address list", d))
    return j


@dataclass(frozen=True)
class Event:
    tick: int
    first: int
    latch: int
    samples: str
    long: bool
    next_tick: int


def observe(line):
    """No logical register values enter this detector."""
    q = line.q
    j = scan(line)
    pulse = q.P << j
    early = q.P*span(j, False)
    a, b = offsets(q, j)
    latch = line.bit(pulse, ray(q, j+1))
    old = line.bit(early-a, ray(q, j+3))
    new = line.bit(early-b, ray(q, j+3))
    long = bool(latch and old != new)
    return Event(line.tick, j, latch, f"{old}{new}", long, line.tick+q.P*span(j, long))


def _write(line, j, start):
    q = line.q
    g = gate(q, j)
    load = start+q.P*(2 << j)*((4+(81 << j)) % 4)
    raw = line.bit(load, ray(q, j+1))
    selector = line.bit(load, g.selector-q.distance())
    result = line.bit(load+g.delay, ray(q, j+1))
    if selector != 1 or result == raw:
        raise AssertionError(("selector", j, selector, raw, result))
    return raw ^ g.bias, result ^ g.bias


def check(line, event, u):
    """Check decoded arithmetic only after observing the exit time."""
    q, j = line.q, event.first
    n = u.index()
    value = step(u)
    if j != depth(n) or event.next_tick-line.tick != q.P*(phase(value.index())-phase(n)):
        raise AssertionError(("timing", event, n))
    first = _write(line, j, 0)
    expected = not (u.bit(j) or u.bit(j+1))
    late = line.bit(29*(q.P << j), ray(q, j+1))
    if not (first == (u.bit(j), event.latch) and event.latch == late
            and (event.samples[0] != event.samples[1]) == expected == event.long):
        raise AssertionError(("latch", event, first, late))
    if event.long:
        middle = q.P*((33+16*j) << j)
        if line.bit(middle, -2) != 1:
            raise AssertionError(("second launch", event))
        second = _write(line, j+1, middle)
        end = event.next_tick-line.tick
        a, b = offsets(q, j)
        if (second != (u.bit(j+1), value.bit(j+1)) or
                line.bit(end-a, ray(q, j+3)) != line.bit(end-b, ray(q, j+3))):
            raise AssertionError(("second write", event, second))
    elif event.latch != value.bit(j):
        raise AssertionError(("short", event))
    head = sum(line.bit(0, i) << i for i in range(len(q.header)))
    if evolve(head, 2*period(len(q.data))-1) != int(q.header[::-1], 2):
        raise AssertionError(("payload", event))
    return value


def replay(u, steps, data="", backend="auto"):
    if steps < 1:
        raise ValueError("need a positive sample count")
    line = Line(u, data)
    log = []
    for _ in range(steps):
        event = observe(line)
        v = check(line, event, u)
        log.append((event, u, v))
        line.advance(event.next_tick)
        u = v
    # Include the final command's first stop in the single-orbit check.
    if scan(line) != depth(u.index()):
        raise AssertionError("final stop")
    return line.verify(backend), log


@dataclass(frozen=True)
class Comparison:
    edit: tuple
    intermediate: int
    common_tick: int
    ordinary: Event
    changed: Event
    twin: Event | None


def compare(j, data="", backend="auto", *, near=False):
    """Check every intervening event and one changed return. No horizon is supplied."""
    if j < 0:
        raise ValueError("negative address")
    q = Board(0, data)
    u = state((15 << j)-1 if near else top(j))
    if near:
        edit = 29*(q.P << j), ray(q, j+1)
    else:
        edit = q.P*span(j, False)-offsets(q, j)[1], ray(q, j+3)
    ordinary = Line(u, data)
    changed = Line(u, data, edit)
    twin = None if near else Line(state(top(j)+(24 << j)), data)
    other = None if near else state(top(j)+(24 << j))
    count = 0
    while True:
        a = observe(ordinary)
        b = observe(changed)
        c = observe(twin) if twin else None
        u = check(ordinary, a, u)
        if twin:
            other = check(twin, c, other)
        if not count:
            old = ordinary.bit(*edit)
            if old != int(not near) or (twin and (a.samples, c.samples) != ("01", "10")):
                raise AssertionError(("gate", old, a, c))
            changed.bit(*edit)
        if a.first > j:
            if near:
                if not (a.first == j+4 and b.first == j+1 and
                        8*(b.next_tick-b.tick) < a.next_tick-a.tick):
                    raise AssertionError(("shortened scan", a, b))
            elif not (a.first == b.first == c.first == j+2 and
                      a.long and not b.long and not c.long and
                      b.next_tick == c.next_tick and (a.latch, b.latch, c.latch) == (1, 0, 0)):
                raise AssertionError(("different arms", a, b, c))
            break
        if a.next_tick != b.next_tick or (twin and a.next_tick != c.next_tick):
            raise AssertionError(("intervening return", a, b, c))
        for line in (ordinary, changed, twin):
            if line:
                line.advance(a.next_tick)
        count += 1
    if 2*(count-1) < j:
        raise AssertionError("too few intervening commands")
    used = ordinary.verify(backend)
    changed.verify(backend)
    if twin:
        twin.verify(backend)
    return used, Comparison((edit[0], sum(edit)), count-1, a.tick, a, b, c)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int, nargs="?", default=0)
    parser.add_argument("y", type=int, nargs="?", default=0)
    parser.add_argument("--data", default="")
    parser.add_argument("--steps", type=int, default=8)
    parser.add_argument("--backend", default="auto")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--compare", type=int, metavar="J")
    modes.add_argument("--near", type=int, metavar="J")
    args = parser.parse_args()
    if args.compare is not None or args.near is not None:
        near = args.near is not None
        used, report = compare(args.near if near else args.compare, args.data, args.backend, near=near)
        print(used, report)
        return
    used, log = replay(Words(args.x, args.y), args.steps, args.data, args.backend)
    print(used)
    print("tick  X Y  address  latch  gate  target  newX newY  return")
    for e, u, v in log:
        print(e.tick, u.x, u.y, e.first, e.latch, e.samples, e.first+int(e.long),
              v.x, v.y, e.next_tick)


if __name__ == "__main__":
    main()
