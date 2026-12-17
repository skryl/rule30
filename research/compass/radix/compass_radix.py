"""Mixed-radix Rule 30 commands with the program inside the Gray records."""

import argparse
from dataclasses import dataclass

from research.compass.chime.compass_chime import Line, _write, phase, ray, scan, span
from research.compass.gray.compass_gray import Words, state
from research.compass.sweep.compass_sweep import Event, Stage, View
from research.compass.tally.compass_tally import calibration, depth


def start(i):
    if i < 0:
        raise ValueError("negative block index")
    return i*(i+5)//2


def active(j):
    """Only the fixed widths 2, 3, 4, ... enter this address test."""
    if j < 0:
        raise ValueError("negative address")
    w = 2
    while j > w:
        j -= w+1
        w += 1
    return j < w


def setting(program, i):
    if i < 0 or i < len(program) and program[i] < 0:
        raise ValueError("negative block or maximum")
    return min(i+2, program[i]) if i < len(program) else i+2


def modulus(program, count):
    if count < 0:
        raise ValueError("negative number of blocks")
    scale = 1
    for i in range(count):
        scale *= 1+setting(program, i)
    return scale


def rank(program, value):
    """Compile a counter and a finite sequence of maxima to a binary rank."""
    if value < 0:
        raise ValueError("negative counter")
    blocks = []
    while value or len(blocks) < len(program):
        i = len(blocks)
        m = setting(program, i)
        value, d = divmod(value, m+1)
        blocks.append((i+2, m, d))
    n = 0
    for w, m, d in reversed(blocks):
        k = m-d if (n ^ (w-m)) & 1 else d
        # The first k bits and the w-m final bits in this Gray block are one.
        g = ((1 << k)-1) | (((1 << (w-m))-1) << (m+1))
        for i in range(w, -1, -1):
            n = (n << 1) | ((n ^ (g >> i)) & 1)
    return n


def recover(n, length=0):
    """Read the complete count and at least length program positions."""
    if min(n, length) < 0:
        raise ValueError("negative rank or length")
    value, scale, maxima = 0, 1, []
    while n or len(maxima) < length:
        w = len(maxima)+2
        g = n ^ (n >> 1)
        zeros = ~g & ((2 << w)-1)
        m, k = zeros.bit_length()-1, (zeros & -zeros).bit_length()-1
        if m < 0 or zeros != (2 << m)-(1 << k):
            raise ValueError("invalid digit")
        d = m-k if (n >> m) & 1 else k
        value += d*scale
        scale *= m+1
        maxima.append(m)
        n >>= w+1
    return value, tuple(maxima)


def pair(n, blocks=1):
    value, program = recover(n, blocks)
    scale = modulus(program, blocks)
    x, d = divmod(value, scale)
    return Words(x, scale-1-d)


def program_for(maximum, u):
    if u.y > maximum:
        raise ValueError("operand exceeds the specified maximum")
    return (0,)*maximum+(maximum,), (maximum+1)*u.x+maximum-u.y


def path(n):
    if n < 0:
        raise ValueError("negative rank")
    zeros = []
    g = n ^ (n >> 1)
    j = 0
    while True:
        if not (n >> j) & 1:
            zeros.append(j)
            if active(j) and not (g >> (j+1)) & 1:
                return tuple(zeros)
        j += 1


def stage(line, offset):
    """Fixed physical observer. It gets no rank, period, or program."""
    view = View(line, offset)
    j = scan(view)
    q = line.q
    pulse = q.P << j
    bias = calibration(q.header, q.distance(j+2), 2*pulse+1)
    latch = view.bit(pulse, ray(q, j+1))
    peer = view.bit((9+6*bias)*pulse, ray(q, j+2))
    return Stage(offset, j, latch, peer, peer if active(j) else 1)


def observe(line):
    offset, stages = 0, []
    while True:
        current = stage(line, offset)
        stages.append(current)
        j = current.address
        pulse = line.q.P << j
        if not current.promote:
            mark = offset+29*pulse
            value = line.bit(mark, ray(line.q, j+1))
            end = 2*offset+line.q.P*span(j, False)
            return Event(line.tick, tuple(stages), line.tick+mark, value, line.tick+end)
        offset += (33+16*j)*pulse


def check(line, event, n):
    """Independent checks run after observing the event from Rule 30."""
    k = event.path[-1]
    v = n ^ ((2 << k)-1)
    g = n ^ (n >> 1)
    if (event.path != path(n) or event.next_tick-line.tick != line.q.P*(phase(v)-phase(n))
            or event.value != ((v ^ (v >> 1)) >> k) & 1):
        raise AssertionError(("timing or output", n, event))
    for gate in event.stages:
        j = gate.address
        old, peer = (g >> j) & 1, (g >> (j+1)) & 1
        if (gate.latch, gate.peer, gate.promote) != (1-old, peer, peer if active(j) else 1):
            raise AssertionError(("gate", n, gate))
        if _write(line, j, gate.offset) != (old, gate.latch):
            raise AssertionError(("receiver", n, gate))
        if gate.promote:
            tick = gate.offset+(33+16*j)*(line.q.P << j)
            if line.bit(tick, ray(line.q, j+1)) != gate.latch:
                raise AssertionError(("handoff", n, gate))
    return v


def replay(program=(), value=0, steps=10, backend="auto"):
    if steps < 1:
        raise ValueError("positive sample count required")
    n = rank(program, value)
    line = Line(state(n), "")
    log = []
    for _ in range(steps):
        event = observe(line)
        v = check(line, event, n)
        total, actual = recover(v, len(program))
        if (v != rank(program, value+1) or total != value+1 or
                any(m != setting(program, i) for i, m in enumerate(actual))):
            raise AssertionError(("counter", n, v, event))
        log.append((event, n, v))
        line.advance(event.next_tick)
        n, value = v, value+1
    if scan(line) != depth(n):
        raise AssertionError("next scan")
    return line.verify(backend), log


@dataclass(frozen=True)
class Comparison:
    edit: tuple
    intermediate: int
    written: Event
    read: Event
    altered: Stage
    excluded_through: int


def compare(program=(), value=14, gap=3, backend="auto"):
    """One autonomous orbit and a comparison with one displayed bit changed."""
    if gap < 1:
        raise ValueError("positive separation required")
    n = rank(program, value)
    ordinary = Line(state(n), "")
    first = observe(ordinary)
    k = first.path[-1]-1
    if k < 0 or first.value:
        raise ValueError("expected a descending pair")
    edit = first.mark, ray(ordinary.q, k+2)
    changed = Line(state(n), "", edit)
    for i in range(gap+1):
        event = observe(ordinary)
        n = check(ordinary, event, n)
        if i == gap:
            if event.path[-1] != k:
                raise ValueError("wrong separation or no consecutive descending pair")
            for expected in event.stages:
                actual = stage(changed, expected.offset)
                if expected.address < k and actual != expected:
                    raise AssertionError(("earlier stage", actual, expected))
            if ((actual.address, actual.latch, actual.peer, actual.promote) !=
                    (k, expected.latch, 1, 1) or (expected.peer, expected.promote) != (0, 0)):
                raise AssertionError(("peer", actual, expected))
            excluded = event.next_tick+ordinary.q.P*span(k, False)
            break
        if i and event.path[-1] >= k:
            raise ValueError("intermediate write too high")
        if observe(changed) != event:
            raise AssertionError(("edited trace", event))
        ordinary.advance(event.next_tick)
        changed.advance(event.next_tick)
    used = ordinary.verify(backend)
    changed.verify(backend)
    return used, Comparison((edit[0], sum(edit)), gap-1, first, event, actual, excluded)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--program", type=int, nargs="*", default=(), metavar="MAXIMUM")
    parser.add_argument("--value", type=int)
    parser.add_argument("--steps", type=int, default=10)
    parser.add_argument("--compare", action="store_true")
    parser.add_argument("--gap", type=int, default=3)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if args.compare:
        value = 14 if args.value is None else args.value
        print(*compare(args.program, value, args.gap, args.backend))
        return
    value = 0 if args.value is None else args.value
    used, log = replay(args.program, value, args.steps, args.backend)
    print(used)
    print("tick  count rank X D  addresses  peers  nextRank nextX nextD  return")
    scale = 1+setting(args.program, 0)
    for i, (event, n, v) in enumerate(log, value):
        print(event.tick, i, n, *divmod(i, scale), ",".join(map(str, event.path)),
              "".join(str(s.peer) for s in event.stages), v, *divmod(i+1, scale), event.next_tick)


if __name__ == "__main__":
    main()
