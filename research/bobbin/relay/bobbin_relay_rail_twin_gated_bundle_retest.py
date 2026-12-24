"""Retest the debited rear and use the answer for repeated physical additions.

Front and guard samples use the ordinary forward runner. The rear test,
reset and selected additions use inverse diagnostics on the sampled frame.
The coordinates in the proof correspond to exponential forward dates.
"""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_count import load, previous_mask, scans
from research.bobbin.relay.bobbin_relay_rail_growth import MARK, PULSE
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_choice import (
    RAY, SIZE, exact as source, launch as base, observe as before,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_stream import SELECTOR
from research.bobbin.relay.bobbin_relay_rail_twin_joint import boundary, trits
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

RESET = 104


def payment(m):
    if m < 0:
        raise ValueError("negative return index")
    return 58 + 12*m


@lru_cache(maxsize=8)
def _header(m):
    """Prepare a fixed western continuation for each choice of m."""
    p = payment(m)
    skip = 2*(15*p-24)
    tail = RESET+skip
    width = tail+SIZE
    chain = sum(SELECTOR << (SIZE*i) for i in range(2+skip//SIZE))
    bridge = 0x320C7071560FC9B460FD3 | (load("0", chain) << 82)
    reset = 0x18 | (0x8458 << 6) | (load("121", bridge) << 22)
    bits = load((PULSE*p)[28:], reset)
    raw = f"{bits % (1 << width):0{width}b}"
    return raw[SIZE:], raw[:SIZE][::-1]


def append(row, m):
    header, period = _header(m)
    stop = RAY+SIZE*m
    width = stop+row.start
    if width < 0 or len(row.left) != SIZE:
        raise ValueError("missing selector tail")
    block = (row.left * (width//SIZE+1))[:width][::-1]
    return Row(header + block + row.data, -stop-len(header), period)


def pair(b):
    """Both inputs have i=1. The original rear is 1 or 2, always positive."""
    return append(base(0, b, 1, 0, 31), 1)


def exact(size, i, j, m):
    row, bias = source(size, i, j)
    return append(row, m), bias


class Reading(NamedTuple):
    front: int
    old_zero: int
    balance: int
    new_zero: int
    counts: tuple[int, ...]


@lru_cache(maxsize=4)
def _capture(row, bias, bound, m, count, backend):
    engine, prior = before(row, bias, bound, m, backend=backend)
    if not prior.debit:
        raise ValueError("front underflow")
    a, b, old = prior.states[-1]
    if b < m:
        raise ValueError("rear underflow")
    ray = RAY+SIZE*m
    cut = row.start+len(row.data)+ray
    width = cut+RESET+SIZE*count
    _, (raw,) = sample(row, [(28, 28-ray-RESET-SIZE*count, width)], backend)
    image = scans(int(raw, 2), width, 15*payment(m)+3)
    return engine, a, old, b-m, cut, width, image


def observe(row, bias, bound, m, count, *, backend="auto", force=None):
    """Setting force is a one-bit intervention on a separate diagnostic copy."""
    if min(bias, bound, m, count) < 0 or force not in (None, 0, 1):
        raise ValueError("expected nonnegative bounds and optional bit")
    engine, a, old, balance, cut, width, image = _capture(row, bias, bound, m, count, backend)
    bit = cut+19
    z = (image >> bit) & 1
    if force is not None:
        image ^= (force ^ z) << bit
    label = z if force is None else force
    entry = previous_mask(image, width)
    counts = []
    for k in range(count+1):
        t = trits(entry, cut+RESET+SIZE*k, 15*(12*k+1))
        q = boundary(t, PULSE, MARK)
        if not 11*k <= q <= 12*k or t[15*q+len(MARK)] != ("0" if label else "2"):
            raise ValueError("bad returned selector")
        counts.append(q-11*k)
    return engine, Reading(a, old, balance, z, tuple(counts))


def dates(d, m, k, r):
    """Direct times and sites for retest and index r of the k-th new count."""
    if d < 7011 or min(m, k, r) < 0 or r > k:
        raise ValueError("invalid budget or sample index")
    u = d+1791+SIZE*m
    t = (1 << u) - 845 - 180*m
    s = (1 << (u+1+SIZE*k)) - 847 - 180*m - 165*k - 15*r
    return (t, t-6623-SIZE*m), (s, s-6707-SIZE*(m+k))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("b", type=int, choices=(0, 1))
    parser.add_argument("--count", type=int, default=3)
    a = parser.parse_args()
    print(observe(pair(a.b), 786, 2, 1, a.count))


if __name__ == "__main__":
    main()
