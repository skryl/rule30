"""Divisibility on a fixed periodic background with two forward cell tracks.

The finite data patch is independent of the divisor. The reader receives
only the row and the divisor. It samples every gate until the first low,
then reports the bit at a fixed spacetime displacement from that event.
"""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_orbit import (
    SPAN, _prefix, slab,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_stream import SELECTOR, SIZE
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


@lru_cache(maxsize=8)
def block(d, positive):
    """Insert d extra selector cards after the first 1,950 rays."""
    if d < 0:
        raise ValueError("negative preset")
    base = slab(positive)
    return base[:-1950] + f"{SELECTOR:0{SIZE}b}"*d + base[-1950:]


@lru_cache(maxsize=8)
def western(d):
    if d < 1:
        raise ValueError("the divisor must be positive")
    return block(d, False)[::-1] + block(d, True)[::-1]*d


@lru_cache(maxsize=12)
def data(i):
    if i < 0:
        raise ValueError("negative input")
    k = max(i-500, 0)
    return _prefix(0, k, 0, 22*k+10, 154*k+634-i)


def machine(d, i):
    return Row(data(i), 408, western(d))


def gate(d, r):
    if d < 1 or r < 0:
        raise ValueError("invalid divisor or stage")
    return (14865+1140*d)*r, 408-(6931+547*d)*r


def answer(d, r):
    t, x = gate(d, r)
    return t+780, x-340


class Report(NamedTuple):
    stage: int
    tick: int
    site: int
    high: bool


def read(row, d, *, backend="auto"):
    """Search successive windows on a valid machine row without an input bound."""
    first, stop = 0, 1
    while True:
        windows = [coord for r in range(first, stop)
                   for coord in [(*gate(d, r), 1), (*answer(d, r), 1)]]
        engine, bits = sample(row, windows, backend)
        for k in range(stop-first):
            if bits[2*k] == "0":
                r = first+k
                return engine, Report(r, *answer(d, r), bits[2*k+1] == "1")
        first, stop = stop, 2*stop


def lag_bit(d, r, z):
    if z < 0:
        raise ValueError("negative lag")
    t, x = answer(d, r)
    return t+(14850+1140*d)*z, x-(6946+547*d)*z


class Division(NamedTuple):
    trigger: Report
    lag: int
    quotient: int
    remainder: int


def divide(row, d, *, backend="auto"):
    """Decode the period count and the delay to the first high.

    A repeated sample call replays the same unedited row. The input integer
    is used only by the encoder, never by this observer.
    """
    engine, report = read(row, d, backend=backend)
    lag = 0
    if not report.high:
        if d == 1:
            raise ValueError("missing unit-divisor reply")
        requests = [(*lag_bit(d, report.stage, z), 1) for z in range(1, d)]
        engine, bits = sample(row, requests, backend)
        lag = 1+bits.index("1")
    return engine, Division(report, lag, report.stage//(d+1), d-lag if lag else 0)


def scan(row, d, stages, bound, *, backend="auto"):
    """Measure the front and rear sign through a requested number of steps."""
    if d < 1 or stages < 1 or bound < 0:
        raise ValueError("invalid report size")
    points = []
    for r in range(stages):
        t = (14850+1140*d)*r
        x = t+408-(SPAN+SIZE*d)*r
        for z in range(bound+r+2):
            points.extend([(t+15*z, x+15*z), (t+780+15*z, x-340+15*z),
                           (t+785+15*z, x-334+15*z)])
    order = sorted(set(points))
    engine, samples = sample(row, [(t, x, 1) for t, x in order], backend)
    bits = dict(zip(order, map(int, samples)))
    visits, pos = [], 0
    for r in range(stages):
        count = bound+r+2
        window = [bits[q] for q in points[pos:pos+3*count]]
        pos += 3*count
        before = window[0::3].index(0)
        after = window[1::3].index(0)
        mark = window[2::3][after]
        visits.append((before, after, mark))
    return engine, tuple(visits)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("divisor", type=int)
    parser.add_argument("input", type=int)
    args = parser.parse_args()
    row = machine(args.divisor, args.input)
    print(divide(row, args.divisor))


if __name__ == "__main__":
    main()
