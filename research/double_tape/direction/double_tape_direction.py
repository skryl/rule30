#!/usr/bin/env python3
"""A physical up/down register, raw zero writes and unbounded carry rays."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_tape.overview.double_tape import _natural, _stock
from research.double_tape.cycles.double_tape_cycles import Strip
from research.general.packets.relay import evolve
from research.general.rule30.rule30 import Row

STEP = 16160


def word(p, q, r, t, s):
    if any(v not in (0, 1) for v in (p, q, r, t, s)):
        raise ValueError("expected five bits")
    return 4*(592+256*p+2*q+r)+2*t+s


def extended(p, q, r, t, s):
    """A single lower marker followed by the 15-bit control word."""
    data = "0"+_stock(-1, 187)+f"{word(p, q, r, t, s):015b}"[::-1]
    return Row(data, start=-2, left=_stock(-103, 101)[::-1], right=_stock(201, 101))


def unpack(x):
    fields = tuple((x >> j) & 1 for j in (10, 3, 2, 1, 0))
    assert word(*fields) == x
    return fields


@dataclass(frozen=True)
class Step:
    tick: int
    direction: int
    before: int
    after: int
    saved: int
    gate: int
    result: int
    zero_before: int | None
    zero_after: int | None


def replay(p, q, r, t, s, steps, *, switches=()):
    """Measure the same five raw rays on every return.

    Each optional switch is a one-cell intervention on ray 196 just
    before the corresponding operation. With no switches, no site is edited.
    """
    _natural(steps, *switches)
    if any(i >= steps for i in switches):
        raise ValueError("switch out of range")
    strip = Strip(extended(p, q, r, t, s), 186, 200, 0)
    x = strip.start
    records = []
    for i in range(steps):
        if i in switches:
            x ^= 1 << 10
        p, q, r, t, s = unpack(x)
        before = q+2*r
        flag = arrival = None
        if not p and t:
            flag = (evolve(x, 1) >> 1) & 1
            arrival = (evolve(x, 3) >> 1) & 1
            assert (flag, arrival) == (int(before == 0), int(before == 1))
        x = strip.advance(x, 2)
        gate = (x >> 2) & 1
        assert gate == r ^ (p & q)
        x = strip.advance(x, 6)
        dp, dq, dr, dt, ds = unpack(x)
        after = dq+2*dr
        assert (dp, dq, dr, dt) == (p, 1-q, r ^ (p == q), t ^ p)
        assert after == (before + (1 if p else -1)) % 4
        if arrival is not None:
            assert ds == s ^ arrival
        if p and t == q:
            assert after+4*ds == (before+4*s+1) % 8
        records.append(Step(STEP*i, p, before, after, s, gate, ds, flag, arrival))
    return records


def rays(p, q, r, t, s, width):
    """Locate rightmost changes after successive powers of two operations."""
    _natural(width)
    row = extended(p, q, r, t, s)
    strip = Strip(row, 136, 200, 0)
    found = []
    x, previous = strip.start, 0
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
    assert tuple(found[:3]) == (189, 188, 186)[:width]
    return tuple(found)


def spill(saved=0, events=4):
    """Read the zero-controlled carry bit and its next downstream operation."""
    _natural(events)
    positions = rays(0, 1, 0, 1, saved, 4)
    strip = Strip(extended(0, 1, 0, 1, saved), positions[3], 200, 0)
    x = strip.start
    offset = 186-positions[3]
    observations = []
    for _ in range(events):
        raw = x >> offset
        assert unpack(raw)[:4] == (0, 1, 0, 1)
        assert (evolve(raw, 3) >> 1) & 1
        z = strip.advance(x, 8)
        source = (z >> offset) & 1
        assert source != raw & 1
        x = strip.advance(z, 24)
        later = strip.advance(x, 8)
        observations.append((source, z & 1, later & 1))
    assert len({a ^ b ^ c for a, b, c in observations}) <= 1
    return positions, observations


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--steps", type=int, default=8)
    parser.add_argument("--up", action="store_true")
    parser.add_argument("--spill", action="store_true")
    args = parser.parse_args()
    if args.spill:
        print(spill(events=args.steps))
    else:
        for entry in replay(int(args.up), 1, 0, 1, 0, args.steps):
            print(entry)
