#!/usr/bin/env python3
"""Replay all 65,536 ticks of a four-cell Rule 30 timing program.

No third-party modules are required. The first four cells are D,C,B,A,
and each raw input register is encoded as a binary number DCBA with
A the low bit. Low addresses come first in the physical seed.
"""
from collections import Counter


PROGRAM = 40198734
PERIOD = 65536


def bit(x, j):
    return (x >> j) & 1


def row(q):
    data = sum(bit(q, i) << (3-i) for i in range(4))
    return (PROGRAM << 4) | data


def read(r):
    return sum(bit(r, i) << (3-i) for i in range(4))


def step(r):
    # Frame with speed +1. The physical positions at tick t are t+i.
    return r ^ ((r >> 1) | (r >> 2))


def signature(outputs):
    return (bit(outputs[0], 0)
            | sum(bit(outputs[a], 1) << (1+a) for a in range(2))
            | sum(bit(outputs[ab], 2) << (3+ab) for ab in range(4))
            | sum(bit(outputs[abc], 3) << (7+abc) for abc in range(6)))


def apply(key, q):
    """Recover a complete parity-constrained triangular action."""
    a, ab, abc = q & 1, q & 3, q & 7
    da = bit(key, 0)
    db = bit(key, 1+a)
    dc = bit(key, 3+ab)
    if abc < 6:
        dd = bit(key, 7+abc)
    else:
        parity = ((key >> 3) & 15).bit_count() & 1
        dd = parity ^ bit(key, 7+a) ^ bit(key, 9+a) ^ bit(key, 11+a)
    return q ^ da ^ (db << 1) ^ (dc << 2) ^ (dd << 3)


def chart():
    initial = list(map(row, range(16)))
    rows = initial
    visits = Counter()
    first = {}
    for t in range(PERIOD):
        outputs = list(map(read, rows))
        key = signature(outputs)
        assert outputs == [apply(key, q) for q in range(16)]
        visits[key] += 1
        first.setdefault(key, t)
        rows = list(map(step, rows))
        assert rows != initial or t+1 == PERIOD
    assert initial == rows and set(visits) == set(range(8192))
    print(f"Checked {16*PERIOD:,} input-time pairs across {len(visits)} actions.")
    print(f"Last first occurrence at tick {max(first.values())}.")
    print(f"Each action occurs {min(visits.values())} to {max(visits.values())} times.")
    return first


def schedule(first, instructions):
    """Read each cumulative action on a separate lap, using one fixed row."""
    state = list(range(16))
    ticks = [0]
    for n, key in enumerate(instructions, 1):
        state = [apply(key, q) for q in state]
        phase = first[signature(state)]
        ticks.append(n*PERIOD+phase)
        assert 0 < ticks[-1] - ticks[-2] < 2*PERIOD
    return ticks


def example(first):
    # Toggle D by A & C, negate A, then repeat.
    keys = [1 << 12, 1, 1 << 12, 1]
    ticks = schedule(first, keys)
    print("D ^= (A & C), A ^= 1, repeated twice")
    print("Readout ticks", ticks)
    # Independent check of the observed action between successive times.
    for q in range(16):
        r = row(q)
        for key, start, end in zip(keys, ticks, ticks[1:]):
            before = read(r)
            for _ in range(start, end):
                r = step(r)
            assert read(r) == apply(key, before)
        assert read(r) == q ^ (bit(q, 2) << 3)


if __name__ == "__main__":
    example(chart())
