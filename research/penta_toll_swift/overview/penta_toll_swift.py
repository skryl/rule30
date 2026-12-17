"""Two ordinary Toll turns accept one operand and emit three raw bits."""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.hidden_tile.holly_home.hidden_tile_holly_home import DATE, DIST, PATCH, SEND, load, preload, stock, word
from research.hidden_tile.holly_six.hidden_tile_holly_six import SPATIAL, VERTICAL, positions
from research.general.orbits.orbits import sample
from research.penta.splice.penta_splice import CLOCK, bits
from research.penta_toll.overview.penta_toll import ANCHOR, PERIOD, PLATE, SENSOR, gate, mapped, put, scan
from research.penta_toll.eye_latch.penta_toll_eye_latch import EDGES, FACE, PICKUP, STATES
from research.penta_toll.station.penta_toll_station import ADDR, ASK, MAPS, PACKETS, SLOTS, codes
from research.general.rule30.rule30 import Row, binary

KEYS = {
    "drop": (283937, (3, 0, 1, 2)),
    "branch": (131186, (3, 1, 0, 2)),
    "burst": (165060, (0, 2, 1, 3)),
    "low": (140420, (3, 2, 0, 1)),
    "idle": (148921, (2, 0, 3, 1)),
    "last": (165060, (0, 2, 1, 3)),
    # Protected entries of subsequent slots of a held group.
    "holdDark": (383139, (1, 4, 2, 0)),
    "holdBranch": (281871, (1, 0, 2, 4)),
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
FANOUT = (("oneLow", False), ("triple", False), ("skip", False),
          ("skip", False), ("stop", False))
# Increasing site order, starting at site 8. Only site 13 varies.
LOW, HIGH = "101001", "101000"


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


def outgoing(toggle, opened=True):
    high = 4 if opened else 1
    return (0, high, high, 0) if toggle else (0, 0, high, high)


@lru_cache(maxsize=4)
def western(program, backend, admissions=None):
    y = ""
    if admissions is None:
        admissions = (True,)*len(program)
    for (mode, toggle), opened in zip(reversed(program), reversed(admissions), strict=True):
        first, second = PAIR[mode]
        y = turn(y, second, outgoing(toggle, opened), opened, backend)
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
    received: str
    taps: str
    alarms: tuple


def install(tail="", program=EXAMPLE, q=0, b=0, *, backend="auto", admissions=None):
    """Finite portion of the western supply, an eight-bit packet, and the east word."""
    binary(tail)
    if q not in (0, 1) or b not in (0, 1) or not program:
        raise ValueError("expected two bits and a nonempty program")
    if any(mode not in PAIR or toggle not in (False, True) for mode, toggle in program):
        raise ValueError("expected a Swift header and a toggle bit")
    admissions = (True,)*len(program) if admissions is None else tuple(admissions)
    if len(admissions) != len(program) or any(a not in (True, False) for a in admissions):
        raise ValueError("expected one admission bit per slot")
    y = western(tuple(program), backend, admissions)
    return Row(y+bits(PACKETS[STATES[2*q+b]], 8)+tail, -len(y))


def replay(tail="", program=EXAMPLE, q=0, b=0, *, backend="auto", full=True,
           admissions=None, flip=None):
    """Check both turns and every pickup. An optional flip is diagnostic only."""
    admissions = (True,)*len(program) if admissions is None else tuple(admissions)
    row = install(tail, program, q, b, backend=backend, admissions=admissions)
    if flip is not None and (flip not in range(len(program)) or not admissions[flip]):
        raise ValueError("expected an open pickup index")
    edit = None if flip is None else (2*PERIOD*(flip+1)-344, PICKUP[1])
    end = -row.start
    points = [(t, SENSOR, 1) for t in range(end+SENSOR+1)] if full else []
    for j in range(len(program)):
        for h in (0, 1):
            t = PERIOD*(2*j+h)
            points.extend([(t, 0, 8), (t+8, -1, 1), (t+10205, -4707, 8),
                           (t+ANCHOR, PLATE, len(SPATIAL))])
            if h == 0:
                points.append((t+5, -1, 1))
            else:
                points.append((t+PICKUP[0], PICKUP[1], 1))
    points.append((end, 0, 8))
    points.sort()
    name, data = sample(row, points, backend, flip=edit)
    column = "".join(v for (_, a, _), v in zip(points, data) if a == SENSOR)
    words = iter(v for (_, a, _), v in zip(points, data) if a != SENSOR)
    def check(s):
        raw = next(words)
        if raw != s:
            raise AssertionError(("packet", raw, s))

    expected, taps, pickups, received = [], "", "", ""
    for j, (mode, toggle) in enumerate(program):
        i = 2*q+b
        mid = halfway(mode)[i]
        check(bits(PACKETS[STATES[i]], 8))
        lights = next(words)+next(words)
        check(bits(PACKETS[mid], 8))
        if (next(words) == SPATIAL) != (mode == "stop" and b and not q):
            raise AssertionError(("plate", j))
        if mid == 2:
            expected.append(2*PERIOD*j+ANCHOR)
        check(bits(PACKETS[mid], 8))
        lights += next(words)
        if lights != triple(mode, q, b):
            raise AssertionError(("taps", j, lights))
        taps += lights
        check(bits(PACKETS[outgoing(toggle, admissions[j])[i]], 8))
        if next(words) == SPATIAL:
            raise AssertionError(("second turn", j))
        pickups += next(words)
        q, b = q ^ (b and toggle), int(admissions[j] and ((pickups[-1] == "1") ^ (flip == j)))
        received += str(b)
    check(bits(PACKETS[STATES[2*q+b]], 8))
    if full:
        alarms = tuple(positions(column, VERTICAL))
        if not alarms == scan(column) == tuple(expected):
            raise AssertionError(("column", alarms, expected))
    return Result(name, pickups, received, taps, tuple(expected))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tail", nargs="?", default="")
    parser.add_argument("--fanout", action="store_true")
    parser.add_argument("--twice", action="store_true", help="run two periods on a single row")
    parser.add_argument("--flip", type=int, help="diagnostic pickup index")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    program = FANOUT if args.fanout else EXAMPLE
    print(replay(args.tail, program*2 if args.twice else program, backend=args.backend, flip=args.flip))
