"""Two ternary registers on Sweep returns and a fixed-site branch comparison."""

import argparse
from dataclasses import dataclass

from research.compass.chime.compass_chime import Line, ray, scan, span
from research.compass.gray.compass_gray import Words, state
from research.compass.sweep.compass_sweep import View, check, observe, stage, target
from research.compass.tally.compass_tally import calibration


def valid(n):
    return n >= 0 and not (n & ~(n >> 1) & (n >> 2))


def code(n):
    """Read low to high. All high zero triples contribute trailing zeros."""
    if not valid(n):
        raise ValueError("rank must be nonnegative without a 101 substring")
    value, scale = 0, 1
    while n:
        if n % 8 in (0, 2, 7):
            value += {0: 0, 2: 1, 7: 2}[n % 8]*scale
            scale *= 3
        n >>= 1
    return value


def pad(n):
    return 2*n+1-(n >> 1) % 2


def align(n, r):
    for _ in range(4):
        if n % 4 == r:
            return n
        n = pad(n)
    raise ValueError("pair outside 0 through 3")


def pack(c):
    if c < 0:
        raise ValueError("negative value")
    digits = []
    while c:
        digits.append(c % 3)
        c //= 3
    n = 0
    for digit in reversed(digits):
        n = 2*align(n, (0, 1, 3)[digit])+int(digit == 2)
    return n


def registers(d, n):
    if d < 0:
        raise ValueError("negative low width")
    x, low = divmod(code(n), 3**d)
    return Words(x, 3**d-1-low)


def initial(d, u):
    if d < 0 or u.y >= 3**d:
        raise ValueError("invalid low width or register")
    n = pack(3**d*(u.x+1)-1-u.y)
    for _ in range(3**d):
        n = pad(n)
    return n


def command(d, u, drop, zero):
    if drop:
        if not d:
            return Words(u.x//3, 0)
        return Words(u.x//3, (2-u.x % 3)*3**(d-1)+u.y//3)
    if zero:
        return Words(u.x+1, 3**d-1)
    return Words(u.x, u.y-1)


def edge(line):
    """Two fixed local readings, regardless of the size of the input."""
    q = line.q
    distance = q.distance(0)-2
    first = line.bit(distance//2, ray(q, 0)) ^ int(distance % 2 == 0)
    bias = calibration(q.header, q.distance(2), 2*q.P+1)
    second = line.bit((7+6*bias)*q.P, ray(q, 2))
    return bool(first and not second)


def zero_signal(d, addresses):
    jobs = set(addresses)
    missing = sum(j not in jobs and j+1 not in jobs and j+2 not in jobs
                  for j in range(addresses[-1]))
    return missing >= d


@dataclass(frozen=True)
class Record:
    tick: int
    inputs: Words
    addresses: tuple
    drop: bool
    zero: bool
    output: Words
    next_tick: int


def replay(n, d, steps, data="", backend="auto"):
    if steps < 1 or d < 0:
        raise ValueError("invalid sample count or low width")
    u = registers(d, n)
    source = state(n)
    line = Line(source, data)
    log = []
    for _ in range(steps):
        event = observe(line)
        drop, zero = edge(line), zero_signal(d, event.path)
        v = command(d, u, drop, zero)
        source = check(line, event, source)
        n = source.index()
        if drop != (event.path[-1] == 0) or zero != (u.y == 0) or v != registers(d, n):
            raise AssertionError(("operation", event, u, v, n))
        log.append(Record(line.tick, u, event.path, drop, zero, v, event.next_tick))
        line.advance(event.next_tick)
        u = v
    # The fixed edge readings come from the next row of the same orbit.
    if edge(line) != (target(n) == 0):
        raise AssertionError("final edge")
    return line.verify(backend), log


def pair(d, x):
    """Low width d+1, common arbitrary high quotient x."""
    if min(d, x) < 0:
        raise ValueError("negative input")
    m = align(pack(x), 0)
    a = 8*(((2*m+1) << (d+2))-1)
    return a, a+(1 << (d+5))


@dataclass(frozen=True)
class Comparison:
    ranks: tuple
    edit: tuple
    signal: tuple
    addresses: tuple
    outputs: tuple
    returns: tuple


def compare(d, x, data="", backend="auto"):
    """The altered line is observed only through the changed scan decision."""
    a, b = pair(d, x)
    lines = [Line(state(n), data) for n in (a, b)]
    q, k = lines[0].q, d+5
    r = ray(q, k)
    edit = q.P*span(0, False), r
    changed = Line(state(a), data, edit)
    start = 391*q.P
    for line in lines+[changed]:
        event = observe(line)
        if not edge(line) or event.next_tick != edit[0]:
            raise AssertionError(("first return", event))
        line.bit(*edit)
        line.advance(event.next_tick)
        one = stage(line, 0)
        two = stage(line, 98*q.P)
        if (one.address, one.promote, two.address, two.promote) != (1, 1, 2, 1):
            raise AssertionError(("first two promotions", one, two))
    delay = start-edit[0]
    flags = tuple(line.bit(delay, r) for line in lines+[changed])
    if flags != (1, 0, 0):
        raise AssertionError(("select", flags))
    # Test every head position through the passed address after the intervention.
    view = View(changed, delay)
    for i in range(1, q.distance(k)-1):
        if view.bit(i//2, -2-i) ^ int(i % 2 == 0):
            raise AssertionError(("early edited stop", i))
    events = tuple(observe(line) for line in lines)
    if (events[0].path != (1, 2, k) or events[1].path[:3] != (1, 2, k+1) or
            events[0].next_tick >= events[1].next_tick):
        raise AssertionError(("second command", events))
    outputs = []
    for line, event, n in zip(lines, events, (a, b)):
        if scan(View(line, delay)) != event.path[2]:
            raise AssertionError(("third address", event))
        source = check(line, event, state(n+1))
        output = registers(d+1, source.index())
        if output != command(d+1, registers(d+1, n+1), edge(line),
                             zero_signal(d+1, event.path)):
            raise AssertionError(("wrong register", output))
        outputs.append(output)
    if outputs != [Words(x, 2*3**d-1), Words(x+1, 3**(d+1)-1)]:
        raise AssertionError(("outcomes", outputs))
    used = [line.verify(backend) for line in lines+[changed]]
    return used[0], Comparison((a, b), (edit[0], sum(edit)), (start, start+r),
                               tuple(e.path for e in events), tuple(outputs),
                               tuple(e.next_tick for e in events))


def moment(n):
    diff = n ^ (n >> 2)
    return sum(i+1 for i in range(diff.bit_length()) if diff & (1 << i))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=1)
    parser.add_argument("--steps", type=int, default=12)
    parser.add_argument("--data", default="")
    parser.add_argument("--backend", default="auto")
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--rank", type=int, default=0)
    modes.add_argument("--initial", type=int, nargs=2, metavar=("X", "Y"))
    modes.add_argument("--compare", type=int, nargs=2, metavar=("D", "X"))
    args = parser.parse_args()
    if args.compare is not None:
        print(*compare(*args.compare, args.data, args.backend))
        return
    n = initial(args.width, Words(*args.initial)) if args.initial else args.rank
    used, log = replay(n, args.width, args.steps, args.data, args.backend)
    print(used, "rank", n)
    print("tick  X Y  addresses  edge  zero  newX newY  return")
    for e in log:
        print(e.tick, e.inputs.x, e.inputs.y, ",".join(map(str, e.addresses)), int(e.drop),
              int(e.zero), e.output.x, e.output.y, e.next_tick)


if __name__ == "__main__":
    main()
