#!/usr/bin/env python3
"""Two modulo-four registers, live zero tests, and an unbounded carry chain."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_tape.overview.double_tape import _natural, _stock
from research.double_tape.cycles.double_tape_cycles import Strip
from research.double_tape.direction.double_tape_direction import STEP, unpack, word
from research.general.packets.relay import evolve
from research.general.rule30.rule30 import Row


def machine(b, *, a=3, saved=1, probe=1, target=1):
    """The only lower marker is the clear on ray -2."""
    _natural(a, b, saved, probe, target)
    if a >= 4 or b >= 4 or max(saved, probe, target) > 1:
        raise ValueError("expected two 2-bit values and three single bits")
    q, r, u, v = a % 2, a // 2, b % 2, b // 2
    data = 4*word(1, q, r, 1-q, saved)+2*u+v
    initial = "0"+_stock(-1, 183)+str(int(target))+str(int(probe))+f"{data:017b}"[::-1]
    return Row(initial, start=-2, left=_stock(-103, 101)[::-1], right=_stock(201, 101))


def fields(x):
    """Read a packed word starting at 182."""
    p, q, r, t, s = unpack(x >> 4)
    assert p == 1 and t == 1-q
    return q+2*r, ((x >> 3) & 1)+2*((x >> 2) & 1), s, (x >> 1) & 1, x & 1


def action(a, b, s):
    if a == 0:
        return (b+1 if s else -b) % 4
    if a == 1:
        return b
    if a == 2:
        return (b+2*s) % 4
    return (b-1 if s else 2-b) % 4


@dataclass(frozen=True)
class Step:
    tick: int
    a: int
    b: int
    saved: int
    zero_after_a: int
    zero_before_b: int
    next_b: int
    probe: int
    target: int
    pulse: int


def replay(b, steps, **inputs):
    """Evolve without edits and check the physical values and observations."""
    _natural(steps)
    strip = Strip(machine(b, **inputs), 182, 200, 0)
    x, records = strip.start, []
    for i in range(steps):
        a, b, s, w, d = fields(x)
        y = x | strip.upper
        arrival, active, save = ((evolve(y, t) >> 5) & 1 for t in (3, 5, 7))
        assert (arrival, active, save) == (a == 3, a != 0, a == 1)
        zero = int(((evolve(y, 1) >> 1) & 1) == w)
        assert zero == (b == 0)
        pulse = evolve(y, 24) & 1
        x = strip.advance(x, 8)
        aa, bb, ss, _, _ = fields(x)
        assert (aa, bb, ss) == ((a+1) % 4, action(a, b, s), s ^ save)
        records.append(Step(i*STEP, a, b, s, arrival, zero, bb, w, d, pulse))
    return records


def rays(row, width):
    """Locate the exact rightmost changes after 1,2,4,... operations."""
    _natural(width)
    strip = Strip(row, 136, 200, 0)
    x, previous, found = strip.start, 0, []
    for k in range(width):
        n = 1 << k
        x = strip.advance(x, 8*(n-previous))
        diff = x ^ strip.start
        while not diff:
            span = min(202+14544*n, 2*(200-strip.lo))
            assert span > 200-strip.lo
            strip = Strip(row, 200-span, 200, 0)
            x = strip.advance(strip.start, 8*n)
            diff = x ^ strip.start
        j = strip.lo+diff.bit_length()-1
        assert -2-14544*n <= j < (found[-1] if found else 190)
        found.append(j)
        previous = n
    assert tuple(found[:5]) == (189, 188, 186, 183, 182)[:width]
    return tuple(found)


@dataclass(frozen=True)
class Write:
    tick: int
    after_b: int
    old_source: int
    source: int
    target: int
    result: int


def cascade(b, blocks, *, target=0):
    """Observe the same phase after each decrement and the next carry."""
    _natural(blocks)
    row = machine(b, target=target)
    positions = rays(row, 6)
    strip = Strip(row, positions[5], 200, 0)
    x, offset, writes = strip.start, 182-positions[5], []
    for m in range(blocks):
        a, before, s, probe, source = fields(x >> offset)
        assert (a, before, s, probe) == (3, b, 1, 1)
        assert ((evolve(x | strip.upper, 24) >> offset) & 1) == source ^ (b == 0)
        z = strip.advance(x, 8)
        aa, after, ss, _, same = fields(z >> offset)
        assert (aa, after, ss, same) == (0, (b-1) % 4, 1, source)
        now = evolve(z | strip.upper, 24)
        observed = (now >> offset) & 1
        assert observed == source ^ (after == 0)
        x = strip.advance(z, 8*15)
        later = evolve(strip.advance(x, 8) | strip.upper, 24)
        writes.append(Write(STEP*(16*m+1)+24, after, source, observed, now & 1, later & 1))
        assert ((x >> offset) & 1) != source
    assert len({w.target ^ w.result ^ w.source for w in writes}) <= 1
    return positions, writes


def fixed(blocks=2):
    """A one-cell input difference changes the operation at the same ray 180."""
    left, right = (cascade(b, blocks) for b in (1, 3))
    assert left[0] == right[0] == (189, 188, 186, 183, 182, 180)
    for a, b in zip(left[1], right[1]):
        assert a.tick == b.tick and a.source != b.source
        assert a.result == a.target ^ (1-a.source)
        assert b.result == b.target ^ (1-b.source)
    return tuple(zip(left[1], right[1]))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--b", type=int, default=1)
    parser.add_argument("--steps", type=int, default=8)
    parser.add_argument("--fixed", action="store_true")
    args = parser.parse_args()
    rows = fixed(args.steps) if args.fixed else replay(args.b, args.steps)
    for row in rows:
        print(row)
