"""Moving scans and one-cell decisions for recursive Rule 30 commands."""

import argparse
from dataclasses import dataclass

from research.compass.chime.compass_chime import Line, _write, phase, ray, scan, span
from research.compass.gray.compass_gray import Words, state
from research.compass.tally.compass_tally import calibration, depth, evolve, period


def target(n):
    if n < 0:
        raise ValueError("negative rank")
    eligible = ~(n | (n >> 2))
    return (eligible & -eligible).bit_length()-1


def path(n):
    return tuple(i for i in range(target(n)+1) if not (n >> i) & 1)


def step(u):
    n = u.index()
    return state(n ^ ((2 << target(n))-1))


@dataclass(frozen=True)
class Stage:
    offset: int
    address: int
    latch: int
    peer: int
    promote: int


@dataclass(frozen=True)
class Event:
    tick: int
    stages: tuple
    mark: int
    value: int
    next_tick: int

    @property
    def path(self):
        return tuple(v.address for v in self.stages)


@dataclass(frozen=True)
class View:
    """Restart the two-cell observer at an offset on this same line."""
    line: Line
    offset: int

    @property
    def q(self):
        return self.line.q

    def bit(self, delay, r):
        return self.line.bit(self.offset+delay, r)


def stage(line, offset):
    view = View(line, offset)
    q = line.q
    j = scan(view)
    pulse = q.P << j
    bias = calibration(q.header, q.distance(j+2), 2*pulse+1)
    latch = view.bit(pulse, ray(q, j+1))
    other = view.bit((1+6*bias)*pulse, ray(q, j+2))
    decision = view.bit((7+6*bias)*pulse, ray(q, j+2))
    return Stage(offset, j, latch, other, decision)


def observe(line):
    """Neither the rank nor a bound on the number of stages is supplied."""
    offset = 0
    stages = []
    while True:
        gate = stage(line, offset)
        stages.append(gate)
        j = gate.address
        pulse = line.q.P << j
        if not gate.promote:
            mark = offset+29*pulse
            value = line.bit(mark, ray(line.q, j+1))
            end = 2*offset+line.q.P*span(j, False)
            return Event(line.tick, tuple(stages), line.tick+mark, value, line.tick+end)
        offset += (33+16*j)*pulse


def check(line, event, u):
    """Independent arithmetic checks performed after the physical event."""
    n = u.index()
    v = step(u)
    q = line.q
    if (event.path != path(n) or event.next_tick-event.tick != q.P*(phase(v.index())-phase(n))
            or v.index() <= n or event.value != v.bit(target(n))):
        raise AssertionError(("transition", n, event))
    for s in event.stages:
        j = s.address
        if ((s.latch, s.peer, s.promote) !=
                (1-u.bit(j), u.bit(j+1), u.bit(j) ^ u.bit(j+1))):
            raise AssertionError(("gate", n, s))
        if _write(line, j, s.offset) != (u.bit(j), s.latch):
            raise AssertionError(("receiver", n, s))
        if s.promote:
            t = s.offset+(33+16*j)*(q.P << j)
            if line.bit(t, ray(q, j+1)) != s.latch:
                raise AssertionError(("transfer", n, s))
    head = sum(line.bit(0, i) << i for i in range(len(q.header)))
    if evolve(head, 2*period(len(q.data))-1) != int(q.header[::-1], 2):
        raise AssertionError(("payload", event))
    return v


def replay(u, steps, data="", backend="auto"):
    if steps < 1:
        raise ValueError("positive sample count required")
    log = []
    line = Line(u, data)
    for _ in range(steps):
        event = observe(line)
        v = check(line, event, u)
        log.append((event, u, v))
        line.advance(event.next_tick)
        u = v
    if scan(line) != depth(u.index()):
        raise AssertionError("final stop")
    return line.verify(backend), log


@dataclass(frozen=True)
class Comparison:
    edit: tuple
    intermediate: int
    ordinary: Event
    alternate: Event
    altered: Stage
    excluded_through: int


def compare(n, data="", backend="auto"):
    """Two ordinary runs and one edit after the first command's last decision."""
    k = target(n)-1
    if k < 0 or n.bit_length() != k+1:
        raise ValueError("rank must be at a fresh positive target")
    u, v = state(n), state(n ^ (4 << k))
    a, b = Line(u, data), Line(v, data)
    first = observe(a)
    edit = first.mark, ray(a.q, k+2)
    changed = Line(u, data, edit)
    count = 0
    while True:
        x, y = observe(a), observe(b)
        u, v = check(a, x, u), check(b, y, v)
        if not count and (x.value, y.value, x.mark) != (1, 0, y.mark):
            raise AssertionError(("write", x, y))
        if x.path[-1] == k:
            if y.path != x.path+(k+3,):
                raise AssertionError(("alternate", x, y))
            for expected in x.stages:
                z = stage(changed, expected.offset)
                if expected.address < k and z != expected:
                    raise AssertionError(("altered prefix", z, expected))
            if (z != y.stages[-2] or (z.address, z.latch, z.peer, z.promote) != (k, 0, 0, 1)
                    or (x.stages[-1].latch, x.stages[-1].peer, x.stages[-1].promote)
                    != (0, 1, 0)):
                raise AssertionError(("divergence", x, y, z))
            excluded = x.next_tick+a.q.P*span(k, False)
            if excluded >= y.next_tick:
                raise AssertionError("premature alternate return")
            break
        z = observe(changed)
        if x.path != y.path or x.next_tick != y.next_tick or x != z:
            raise AssertionError(("earlier dates", x, y, z))
        for line in (a, b, changed):
            line.advance(x.next_tick)
        count += 1
    used = a.verify(backend)
    b.verify(backend)
    changed.verify(backend)
    return used, Comparison((edit[0], sum(edit)), count-1, x, y, z, excluded)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int, nargs="?", default=0)
    parser.add_argument("y", type=int, nargs="?", default=0)
    parser.add_argument("--steps", type=int, default=10)
    parser.add_argument("--data", default="")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--compare", type=int, metavar="RANK")
    args = parser.parse_args()
    if args.compare is not None:
        print(*compare(args.compare, args.data, args.backend))
        return
    used, log = replay(Words(args.x, args.y), args.steps, args.data, args.backend)
    print(used)
    print("tick  X Y  addresses  decisions  newX newY  return")
    for e, u, v in log:
        print(e.tick, u.x, u.y, ",".join(map(str, e.path)),
              "".join(str(s.promote) for s in e.stages), v.x, v.y, e.next_tick)


if __name__ == "__main__":
    main()
