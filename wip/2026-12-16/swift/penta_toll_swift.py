"""Two ordinary Toll turns accept one operand and emit three raw bits."""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from hidden_tile_holly_home import DATE, DIST, PATCH, SEND, load, preload, stock, word
from hidden_tile_holly_six import SPATIAL, VERTICAL, positions
from orbits import sample
from penta_splice import CLOCK, bits
from penta_toll import ANCHOR, PERIOD, PLATE, SENSOR, gate, mapped, put, scan
from penta_toll_eye_latch import EDGES, FACE, PICKUP, STATES
from penta_toll_station import ADDR, ASK, MAPS, PACKETS, SLOTS, codes
from rule30 import Row

KEYS = {
    "drop": (283937, (3, 0, 1, 2)),
    "branch": (131186, (3, 1, 0, 2)),
    "burst": (165060, (0, 2, 1, 3)),
    "low": (140420, (3, 2, 0, 1)),
    "idle": (148921, (2, 0, 3, 1)),
    "last": (165060, (0, 2, 1, 3)),
}
PAIR = {
    "skip": ("drop", "idle"),
    "oneLow": ("drop", "low"),
    "oneHigh": ("branch", "idle"),
    "choose": ("branch", "low"),
    "triple": ("burst", "last"),
    "stop": ("drop", "burst"),
}
EXAMPLE = (("choose", False), ("stop", False))


def commands(key, dest):
    raw, image = KEYS[key]
    labels = tuple(MAPS[0][ASK[0][s]] for s in image)
    assert len(set(labels)) == len(dest) == 4
    table = tuple(dest[labels.index(s) if s in labels else 3] for s in range(5))
    header = (raw, CLOCK, CLOCK, CLOCK) + SLOTS[0] + tuple(codes([0]))
    return header + mapped(table) + 76*mapped(range(5))


def entrance(future, backend):
    """The open gate used on the second turn of a pair."""
    y = load((212580,) + (CLOCK,)*14, future, backend)
    edge = tuple((EDGES >> (2*i)) & 3 for i in range(236))
    y = preload(y, 236, edge, backend)
    rim = tuple(stock(73+11*t-DIST-2) + 2*stock(73+11*t-DIST-1) for t in range(101))
    y = preload(y+word(FACE, 312)[:310], DATE, rim, backend)
    plate = "".join(str(stock(73+i)) for i in range(-DIST-2, -29))
    y = preload(y+plate+word(PATCH, 29), 640, (0,), backend)
    y = load(SEND, y+"0"*1280, backend)
    y = load((327684,)*4, y, backend)
    return put(y, 1120577, 22, backend)


def turn(future, key, dest, opened, backend):
    y = (entrance if opened else gate)(future, backend)
    for _ in range(3):
        y = load((CLOCK,), y, backend)
        y = put(y, 136166, 18, backend)
    return load(commands(key, dest), y, backend)


def halfway(mode):
    return STATES if mode == "stop" else ADDR["low"]


def outgoing(toggle):
    return (0, 4, 4, 0) if toggle else (0, 0, 4, 4)


@lru_cache(maxsize=4)
def western(program, backend):
    y = ""
    for mode, toggle in reversed(program):
        first, second = PAIR[mode]
        y = turn(y, second, outgoing(toggle), True, backend)
        y = turn(y, first, halfway(mode), False, backend)
    assert len(y) == 2*PERIOD*len(program)
    return y


def triple(mode, q, b):
    if mode == "triple":
        return str(b)*3
    return "0"+str(int(b and q and mode in ("choose", "oneHigh")))+str(int(
        b and (mode == "stop" or (not q and mode in ("choose", "oneLow")))))


class Result(NamedTuple):
    backend: str
    pickups: str
    taps: str
    alarms: tuple


def replay(tail="", program=EXAMPLE, q=0, b=0, *, backend="auto"):
    if q not in (0, 1) or b not in (0, 1) or not program:
        raise ValueError("expected two bits and a nonempty program")
    y = western(tuple(program), backend)
    row = Row(y+bits(PACKETS[STATES[2*q+b]], 8)+tail, -len(y))
    points = [(t, SENSOR, 1) for t in range(len(y)+SENSOR+1)]
    for j in range(len(program)):
        for h in (0, 1):
            t = PERIOD*(2*j+h)
            points.extend([(t, 0, 8), (t+8, -1, 1), (t+10205, -4707, 8),
                           (t+ANCHOR, PLATE, len(SPATIAL))])
            if h == 0:
                points.append((t+5, -1, 1))
            else:
                points.append((t+PICKUP[0], PICKUP[1], 1))
    points.append((len(y), 0, 8))
    points.sort()
    name, data = sample(row, points, backend)
    column = "".join(v for (_, a, _), v in zip(points, data) if a == SENSOR)
    words = iter(v for (_, a, _), v in zip(points, data) if a != SENSOR)
    expected, taps, pickups = [], "", ""
    for j, (mode, toggle) in enumerate(program):
        i = 2*q+b
        mid = halfway(mode)[i]
        assert next(words) == bits(PACKETS[STATES[i]], 8)
        lights = next(words)+next(words)
        assert next(words) == bits(PACKETS[mid], 8)
        assert (next(words) == SPATIAL) == (mode == "stop" and b and not q)
        if mid == 2:
            expected.append(2*PERIOD*j+ANCHOR)
        assert next(words) == bits(PACKETS[mid], 8)
        lights += next(words)
        assert lights == triple(mode, q, b)
        taps += lights
        assert next(words) == bits(PACKETS[outgoing(toggle)[i]], 8)
        assert next(words) != SPATIAL
        q, b = q ^ (b and toggle), int(next(words))
        pickups += str(b)
    assert next(words) == bits(PACKETS[STATES[2*q+b]], 8)
    alarms = tuple(positions(column, VERTICAL))
    assert alarms == scan(column) == tuple(expected)
    return Result(name, pickups, taps, alarms)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tail", nargs="?", default="")
    args = parser.parse_args()
    print(replay(args.tail))
