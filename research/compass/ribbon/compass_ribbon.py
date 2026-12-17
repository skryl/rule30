#!/usr/bin/env python3
"""Simulate a raw remote controlled flip by ordinary Rule 30 updates."""
from itertools import product
from random import Random

from research.compass.overview.compass import stock
from research.general.traveling_nand.front import tick


def layout(mode, level):
    """Return duration, distance, and guaranteed raw memory width."""
    if mode == "bare":
        t = 202 * 16**level
        return t, (9*t+22)//10, 4*level
    if mode not in ("positive", "negative"):
        raise ValueError(mode)
    t = 808 * 16**level
    return t, 57+9*((t-38)//10), 4*level+2


def sample(mode, level, c, a, b, memory=0, wake=0):
    """The low bit of memory lies on the earliest restored ray."""
    t, d, n = layout(mode, level)
    bare = mode == "bare"
    assert not (bare and wake)
    assert 0 <= memory < (1 << n)
    mask = {"bare": 0, "positive": 38625, "negative": 75489}[mode]
    width = 2*t+(d if bare else 1)+1
    cells = bytearray(stock(j-94) for j in range(width))
    cells[0], cells[1], cells[d] = c, a, b
    for k in range(18):
        cells[d-18+k] ^= (mask >> k) & 1
    if not bare:
        # Vary the entire reachable exterior, including its first bit.
        for k in range(width-d-1):
            cells[d+1+k] = (wake >> k) & 1
    x = int("".join(map(str, reversed(cells))), 2)
    x = (x << n) | memory
    for _ in range(t):
        x = tick(x)
    got = (x >> n) & 1
    assert got == (c ^ (a & (b ^ (mode == "negative"))))
    assert (x >> (n+1)) & 1 == a
    assert x & ((1 << n)-1) == memory
    if bare:
        assert (x >> (n+d)) & 1 == b
    else:
        # The restored memory and fresh answer immediately drive the next gate.
        assert (tick(x) >> (n-2)) & 1 == ((memory >> (n-2)) & 1) ^ (
            (memory >> (n-1)) | got)
    return got


def check():
    rng = Random(101)
    for mode in ("bare", "positive", "negative"):
        for level in range(2):
            t, d, n = layout(mode, level)
            for c, a, b in product(range(2), repeat=3):
                sample(mode, level, c, a, b, rng.getrandbits(n),
                       0 if mode == "bare" else rng.getrandbits(2*t+1-d))
            print(f"{mode:8}  time {t:5}  remote {d:5}  restored {n}  all eight inputs")


if __name__ == "__main__":
    check()
