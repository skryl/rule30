"""Replay two open pickups and a recurring stationary XOR decision."""
from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly_six.hidden_tile_holly_six import SPATIAL
from research.general.orbits.orbits import sample
from research.penta_toll.overview.penta_toll import ANCHOR, PERIOD, PLATE
from research.penta_toll.eye_latch.penta_toll_eye_latch import HOLD, PICKUP, STATES, TAIL, XOR, install, tape
from research.penta_toll.station.penta_toll_station import PACKETS, bits, western
from research.general.rule30.rule30 import Row

TEST = ("report", (0, 0, 2, 2), 0)
REPEAT = ("report", (0, 2, 0, 2), 0)


@lru_cache(maxsize=4)
def prefix(count, backend):
    """A common finite part of the infinite input-independent controller."""
    if count < 3:
        raise ValueError("a double observation needs at least three report cards")
    future = western((TEST,) + (REPEAT,)*(count-1), backend)
    west = install(HOLD, install(XOR, future, backend), backend)
    assert west.endswith(tape((HOLD, XOR), backend))
    return west


def observations(q, b, count=3, *, invert=False, backend="auto"):
    """Observe the plate on report dates. Lean also checks all other start ticks."""
    if q not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two input bits")
    west = prefix(count, backend)
    packet = bits(PACKETS[STATES[2*q+b]], 8)
    row = Row(west+packet+TAIL, -len(west))
    points = [(2*PERIOD, 0, 8)]
    points.extend((k*PERIOD+ANCHOR, PLATE, len(SPATIAL)) for k in range(2, count+2))
    name, data = sample(row, points, backend, flips=[PICKUP] if invert else [])
    control = q ^ b ^ int(invert)
    operand = (q | (1-b)) if invert else q
    assert data[0] == bits(PACKETS[STATES[2*control+operand]], 8)
    return name, tuple(w == SPATIAL for w in data[1:])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--invert", action="store_true", help="flip site 220 at tick 69193")
    parser.add_argument("--count", type=int, default=3)
    args = parser.parse_args()
    for x in range(2):
        for y in range(2):
            runner, seen = observations(x, y, args.count, invert=args.invert, backend=args.backend)
            print(runner, f"{x}{y}", "".join(str(int(a)) for a in seen))
