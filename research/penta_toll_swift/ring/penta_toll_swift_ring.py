"""Autonomous two-bit Swift FIFO. All measurements use one ordinary Rule 30 orbit."""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product
from typing import NamedTuple

from research.hidden_tile.holly_home.hidden_tile_holly_home import load, preload
from research.hidden_tile.holly_six.hidden_tile_holly_six import SPATIAL, VERTICAL, positions
from research.general.orbits.orbits import sample
from research.penta.splice.penta_splice import CLOCK, bits
from research.penta_toll.overview.penta_toll import ANCHOR, PERIOD, PLATE, SENSOR, scan
from research.penta_toll.eye_latch.penta_toll_eye_latch import EDGES, STATES
from research.penta_toll_swift.overview.penta_toll_swift import PACKETS, turn
from research.general.rule30.rule30 import Row

WARMUP = 344
# Low 267 bits of Eye.center, shared by both phases. Sites -59 through 207.
PREFIX = 0x1FFF3E0269C57ADA352D0385232F70D52F70D52F54D00F6A6FEA926B049F06112D4CA0
LETTERS = ("111111111100", "011001101000")


def word(a, b):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two bits")
    return LETTERS[int(b)] + str(int(a))


def assign(k, q, bit):
    """An involution identifies the two stored bits at every turn."""
    match k % 8:
        case 2 | 3:
            return bit, q
        case 4 | 6:
            return 1-q, bit
        case 5 | 7:
            return q, 1-bit
        case _:
            return q, bit


def address(q, bit):
    return STATES[2*q+bit]


@lru_cache(maxsize=4)
def western(turns, backend):
    """Build the finite western interval needed for this test's complete light cone."""
    if turns < 1:
        raise ValueError("expected at least one Toll turn")
    y = ""
    for k in reversed(range(turns)):
        dest = tuple(address(*assign(k+1, *assign(k, q, bit)))
                     for q, bit in product(range(2), repeat=2))
        key = "burst" if k % 8 in (0, 1, 3) else "drop"
        y = turn(y, key, dest, False, backend)
    target = load((212580,) + (CLOCK,)*14, y, backend)
    edge = tuple((EDGES >> (2*i)) & 3 for i in range(87, 236))
    left = preload(target, 149, edge, backend)
    assert len(left)+59 == WARMUP + PERIOD*turns
    return left + bits(PREFIX % (1 << 267), 267)


def install(a, b, *, turns=10, east="0", backend="auto"):
    data = word(a, b)
    return Row(western(turns, backend)+data, -WARMUP-PERIOD*turns, right=east)


class Result(NamedTuple):
    backend: str
    received: str
    taps: str
    alarms: tuple[int, ...]
    reports: tuple[int, ...]


def replay(a, b, *, turns=10, east="0", backend="auto", full=True):
    """Check the input, packets, taps, plates and optionally the complete sensor column."""
    row = install(a, b, turns=turns, east=east, backend=backend)
    end = -row.start
    points = [(t, SENSOR, 1) for t in range(end+SENSOR+1)] if full else []
    points.append((0, 208, 13))
    for k in range(turns):
        start = WARMUP + PERIOD*k
        points.extend([(start, 0, 8), (start+5, -1, 1), (start+8, -1, 1),
                       (start+ANCHOR, PLATE, len(SPATIAL))])
    points.append((end, 0, 8))
    points.sort()
    name, data = sample(row, points, backend)
    column = "".join(v for (_, j, _), v in zip(points, data) if j == SENSOR)
    trace = iter(v for (_, j, _), v in zip(points, data) if j != SENSOR)
    assert next(trace) == word(a, b)
    alarms = []
    incoming = taps = ""
    for k in range(turns):
        packet = next(trace)
        assert packet == bits(PACKETS[address(*assign(k, b, a))], 8)
        early, late = next(trace), next(trace)
        if k % 2 == 0:
            incoming += packet[4]
            taps += early
        taps += late
        if next(trace) == SPATIAL:
            alarms.append(WARMUP+PERIOD*k+ANCHOR)
    assert next(trace) == bits(PACKETS[address(*assign(turns, b, a))], 8)
    alarms = tuple(alarms)
    if full:
        assert alarms == tuple(positions(column, VERTICAL)) == scan(column)
    reports = tuple(t for t in alarms if t+PERIOD in alarms)
    return Result(name, incoming, taps, alarms, reports)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--turns", type=int, default=10)
    parser.add_argument("--east", default="0")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for a, b in product(range(2), repeat=2):
        print(a, b, replay(a, b, **vars(args)), flush=True)
