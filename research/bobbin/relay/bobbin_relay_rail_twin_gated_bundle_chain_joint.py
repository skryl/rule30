"""Pulse-level and full Rule 30 replays of the joint zero test.

At each stage two consecutive values at one site give 10 while
the rear is draining, 01 on release, and 00 forever afterward.
The second value alone picks the addressed stage.
"""

from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_orbit import (
    PLUS, SPAN, _prefix, slab,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def two_bits(trits):
    """The two low rays of the PLUS record, with an incoming carry word."""
    word = PLUS & 3
    busy = clear = None
    for t, c in enumerate(trits, 1):
        pair = (word << 2) | int(c)
        word ^= (pair | (pair >> 1)) & 3
        if t == 7:
            busy = word & 1
        if t == 8:
            clear = word >> 1
    return busy, clear, word


@lru_cache(maxsize=8)
def data(i, j):
    if min(i, j) < 0:
        raise ValueError("negative count")
    k = (i+j+11)//22
    return _prefix(0, k, 0, 22*k+10-j, 154*k+634-i-j)


def encode(i, j):
    return Row(slab(1)*j+data(i, j), 408-SPAN*j, slab(0)[::-1])


def position(i, r):
    if min(i, r) < 0:
        raise ValueError("negative address")
    return 292+15*i+14850*r, 292+15*i-6946*r


def replay(i, j, stages, *, backend="auto"):
    if stages < 1:
        raise ValueError("no stages to check")
    windows = []
    for r in range(stages):
        t, z = position(i, r)
        windows.extend([(t, z, 1), (t+1, z, 1)])
    engine, bits = sample(encode(i, j), windows, backend)
    pairs = tuple("".join(bits[k:k+2]) for k in range(0, 2*stages, 2))
    expected = tuple("10" if r < j else "01" if r == j else "00" for r in range(stages))
    if expected != pairs:
        raise ValueError((expected, pairs))
    return engine, pairs


if __name__ == "__main__":
    for i, j in [(0, 0), (0, 1), (0, 9), (4, 3), (15, 4), (2, 24)]:
        print(i, j, replay(i, j, j+5), flush=True)
