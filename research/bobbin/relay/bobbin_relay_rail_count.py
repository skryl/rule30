"""Reproduce the unary count and fixed-output equality comparisons.

A parallel prefix of the three-state scan transducer evaluates each
backward step using bit masks across the whole moving ray window.
This does not enumerate the exponentially many physical ticks.
"""
from __future__ import annotations

import argparse
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail import compile_prefix, fill

PULSE = "0212020"
WAVE28 = 0x30F4C3D


def previous_mask(x: int, width: int) -> int:
    """One inverse scan. Each bit holds a separate segment's output trit.

    A segment maps cold, warm and hot to three trits (a,b,c). A hot mask
    and a warm mask encode each trit, with neither set representing cold.
    Each round composes segments at distance d and doubles d. The missing
    negative-index inputs to the left shift are zero, encoding the cold start.
    """
    mask = (1 << width) - 1
    ah = x & mask
    aw = bw = 0
    bh, ch, cw = mask ^ ah, mask ^ ah, ah
    d = 1
    while d < width:
        a, b, c = (ah << d) & mask, (bh << d) & mask, (ch << d) & mask
        u, v, w = (aw << d) & mask, (bw << d) & mask, (cw << d) & mask
        h1, h2, w1, w2 = ah ^ ch, ah ^ bh, aw ^ cw, aw ^ bw
        ah, bh, ch = (
            ah ^ (a & h1) ^ (u & h2), ah ^ (b & h1) ^ (v & h2), ah ^ (c & h1) ^ (w & h2)
        )
        aw, bw, cw = (
            aw ^ (a & w1) ^ (u & w2), aw ^ (b & w1) ^ (v & w2), aw ^ (c & w1) ^ (w & w2)
        )
        d *= 2
    return ah


def scans(x: int, width: int, steps: int) -> int:
    for _ in range(steps):
        x = previous_mask(x, width)
    return x


def load(trits: str, x: int) -> int:
    for q in reversed(trits):
        x = fill(x, int(q))
    return x


def command(bit: int, tail: int) -> int:
    plate = (tail << 32) | (WAVE28 << 4) | 2 | bit
    return WAVE28 | (load(PULSE + "0", plate) << 28)


def stream(bits: str, *, flip: int | None = None) -> list[int]:
    """Read the actual unary marker following each generated control."""
    if set(bits) - set("01"):
        raise ValueError("expected a binary word")
    w = 7 + 60*len(bits)
    x = 0
    for b in reversed(bits):
        x = command(int(b), x)
    x = (0x31 | (x << 7)) & ((1 << w) - 1)
    cut, counts = 7, [0]
    for j, b in enumerate(bits):
        x = scans(x, w, 8)
        assert (x >> (cut+28)) & 1 == int(b)
        if flip == j:
            x ^= 1 << (cut+28)
        cut += 60
        # Separate returns on the same unmodified window at seven-tick intervals.
        y = scans(x, cut, 8)
        for r in range(j+2):
            if (y >> (cut-1)) & 1:
                counts.append(r)
                break
            y = scans(y, cut, 7)
        else:
            raise AssertionError("missing unary marker")
    return counts


def width(n: int) -> int:
    return 58 + 1980*n


def cut(n: int) -> int:
    return 7 + 1080*n


def seed(n: int, i: int, q: int) -> int:
    """Direct compiler, before splitting the operand and query."""
    if not 0 <= i <= n or not 0 <= q <= n:
        raise ValueError("operand and query must be in [0,n]")
    x = compile_prefix("0" * (24*(n-q)+1)) << (828*q)
    x = load("02120", 0x552D | (load("121", x) << 15))
    for _ in range(9*(n+q)):
        x = load(PULSE + "0", 3 | (x << 4))
    for t in reversed(range(18*n)):
        x = command(int(t >= 9*(n-i)), x)
    return (0x31 | (x << 7)) & ((1 << width(n)) - 1)


@lru_cache(maxsize=128)
def operand(n: int, i: int) -> int:
    return seed(n, i, 0) & ((1 << cut(n)) - 1)


@lru_cache(maxsize=128)
def query(n: int, q: int) -> int:
    return seed(n, 0, q) >> cut(n)


def assembled(n: int, i: int, q: int) -> int:
    return operand(n, i) | (query(n, q) << cut(n))


def read(n: int, i: int, q: int) -> int:
    """The final site and date use n alone. Correctness is promised for q <= i."""
    x = scans(assembled(n, i, q), width(n), 288*n+11)
    return (x >> (31+1980*n)) & 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("-n", type=int, default=3)
    args = parser.parse_args()
    n = args.n
    print("Run lengths", stream("11101110"))
    print("Invert contact 3", stream("11101110", flip=3))
    print(f"q <= i <= {n}, tick 2^{width(n)} - {288*n+11}, ray {31+1980*n}")
    for i in range(n+1):
        values = [read(n, i, q) for q in range(i+1)]
        assert values == [0]*i + [1]
        print(f"i={i}  " + " ".join(map(str, values)))


if __name__ == "__main__":
    main()
