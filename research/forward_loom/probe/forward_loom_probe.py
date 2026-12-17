"""First possible distinction at one stationary Rule 30 site.

The western half is chosen for a pair of candidate words. Both
executions use exactly that same half and ordinary Rule 30.
"""

from argparse import ArgumentParser
from typing import NamedTuple


def step(x):
    return (x << 1) ^ (x | (x >> 1))


def hop(x):
    return x ^ ((x >> 1) | (x >> 2))


def letter(x):
    return x & 1, int(bool(x & 3))


def split(x, y, limit=8192):
    if min(x, y, limit) < 0:
        raise ValueError("negative argument")
    a, b = x, y
    for r in range(limit):
        if letter(a) != letter(b):
            return r, int((a & 1) == (b & 1))
        a, b = hop(a), hop(b)
        if (a, b) == (x, y):
            return None
    raise ValueError("no distinction or cycle within the search limit")


def sample(x, d):
    for _ in range(d):
        x = hop(x)
    return x & 1


def commands(x, r, extra):
    """Interleave the zero diagonal with compulsory high clock ticks."""
    result = []
    if extra:
        result.append((1, x & 1))
        x = step(x) ^ 1
    for d in range(r, -1, -1):
        c = sample(2*x, d)
        result.append((c, x & 1))
        x = step(x) ^ c
        if d:
            result.append((1, x & 1))
            x = step(x) ^ 1
    return result


def weave(plan, size=None, after=None):
    """Outward order from site 0. Each entry prescribes sites 0 and 1."""
    if size is None:
        size = 4*len(plan)
    if after is None:
        p = bytearray(1-(i % 2) for i in range(size))
    else:
        p = bytearray(after[:size])
        p.extend(1-(i % 2) for i in range(len(p), size))
    for a, b in reversed(plan):
        for j in range(size):
            p[j], a, b = a, p[j] ^ (a | b), a
    return bytes(p)


def packed(rail, x, n):
    """Lowest site is -n. The east starts at site 1."""
    u = x
    for i in range(n+1):
        u = 2*u + (rail[i] if i < len(rail) else 1-(i % 2))
    return u


class Report(NamedTuple):
    depth: int
    extra: int
    gap: int
    first_difference: int
    width: int


def replay(x, y, limit=8192, extra_ticks=24, suffixes=None):
    """Return None for a certified common cycle. An exhausted budget raises."""
    if extra_ticks < 1:
        raise ValueError("need at least one extra tick")
    s = split(x, y, limit)
    if s is None:
        return None
    r, extra = s
    plan = commands(x, r, extra)
    t = 2*r + extra
    assert len(plan) == t+1
    width = 4*len(plan)
    rail = weave(plan, width+8)
    assert rail[width:] == bytes([1, 0]*4)
    n = t+extra_ticks
    if suffixes is not None:
        if min(suffixes) < 0:
            raise ValueError("negative suffix")
        x, y = (z % (1 << (t+1)) + (u << (t+1))
                for z, u in zip((x, y), suffixes))
    a, b = packed(rail, x, n), packed(rail, y, n)
    prev_a = prev_b = 1
    for i in range(n+1):
        ca, cb = (a >> n) & 1, (b >> n) & 1
        if i <= t:
            assert ca == cb == plan[i][0]
        else:
            assert ca == 1
        if r+extra <= i <= t:
            assert not ((a >> (n+t-i)) & 1)
        assert prev_a or ca
        if i <= t:
            assert prev_b or cb
        if i == t+1:
            assert not (prev_b or cb)
        prev_a, prev_b = ca, cb
        a, b = step(a), step(b)
    return Report(r, extra, t, t+1, width)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=lambda z: int(z, 0), help="quiet candidate")
    parser.add_argument("y", type=lambda z: int(z, 0), help="signalling candidate")
    parser.add_argument("--limit", type=int, default=8192)
    args = parser.parse_args()
    report = replay(args.x, args.y, args.limit)
    print(report if report else "Common cycle. No stationary distinction.")
