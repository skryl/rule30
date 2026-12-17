"""Alternate the 312-cell entrance and a protected Toll report on ordinary Rule 30."""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.hidden_tile.holly_home.hidden_tile_holly_home import load
from research.hidden_tile.holly_six.hidden_tile_holly_six import SPATIAL, VERTICAL, positions
from research.general.orbits.orbits import sample
from research.penta.splice.penta_splice import CLOCK, bits
from research.penta_toll.overview.penta_toll import ANCHOR, MARK, PERIOD, PLATE, SENSOR, gate, put, scan
from research.penta_toll.eye_latch.penta_toll_eye_latch import FACE, PICKUP, STATES, XOR, install
from research.penta_toll.station.penta_toll_station import commands
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import PACKETS

MESSAGES = (0x7cd507, 0x8c19a7, 0xef4d82, 0xffe252)


def report(future, backend):
    """Launch the packet already received, with a protected return."""
    y = gate(future, backend)
    for _ in range(3):
        y = load((CLOCK,), y, backend)
        y = put(y, 136166, 18, backend)
    y = load(commands("report", STATES, 0), y, backend)
    assert len(y) == PERIOD + len(future)
    return y


@lru_cache(maxsize=4)
def western(count, backend):
    """The first 2*count turns of one repeating program. No input bits."""
    y = ""
    for _ in range(count):
        y = install(XOR, report(y, backend), backend)
    return y


class Result(NamedTuple):
    backend: str
    phases: str
    pickups: str
    alarms: tuple


def replay(q, east, count=1, *, right="0", backend="auto"):
    """Vary the initial packet phase and site 15 outside the packet."""
    if q not in (0, 1) or east not in (0, 1) or count < 1:
        raise ValueError("expected two bits and a positive number of rounds")
    west = western(count, backend)
    state = STATES[2*q]
    row = Row(west + bits(PACKETS[state], 8) + "0"*7 + str(east), -len(west), right=right)
    points = [(t, SENSOR, 1) for t in range(len(west)+SENSOR+1)]
    for i in range(2*count):
        t = i*PERIOD
        points.extend([(t, -1, 9), (t+8, -1, 1), (t+10205, -4707, 8),
                       (t+ANCHOR, PLATE, len(SPATIAL))])
        if i % 2 == 0:
            points.extend([(t+69106, -146, 312), (t+PICKUP[0], PICKUP[1], 1),
                           (t+69342, 90, 24)])
    points.append((len(west), 0, 8))
    points.sort()
    name, data = sample(row, points, backend)
    column = "".join(v for (_, a, _), v in zip(points, data) if a == SENSOR)
    words = iter(v for (_, a, _), v in zip(points, data) if a != SENSOR)
    expected, phases, pickups = [], "", ""
    for i in range(2*count):
        assert next(words) == "0"+bits(PACKETS[state], 8)
        assert next(words) == "0"
        launch = XOR[STATES.index(state)] if i % 2 == 0 else state
        assert next(words) == bits(PACKETS[launch], 8)
        assert (next(words) == SPATIAL) == (launch == 2)
        assert (column[i*PERIOD+MARK] == "0") == (launch == 2)
        if i % 2 == 0:
            assert next(words) == bits(FACE, 312)
            q, b = launch//4, int(next(words))
            assert next(words) == bits(MESSAGES[2*q+b], 24)
            state = STATES[2*q+b]
            phases += str(q)
            pickups += str(b)
        elif launch == 2:
            expected.append(i*PERIOD+ANCHOR)
    assert next(words) == bits(PACKETS[state], 8)
    alarms = tuple(positions(column, VERTICAL))
    assert alarms == scan(column) == tuple(expected)
    return Result(name, phases, pickups, alarms)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("phase", type=int, choices=(0, 1))
    parser.add_argument("east", type=int, choices=(0, 1))
    parser.add_argument("--count", type=int, default=1)
    args = parser.parse_args()
    print(replay(args.phase, args.east, args.count))
