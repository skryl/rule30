"""One stationary Rule 30 bit with a six-tick vertical heartbeat."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward_loom_braid.bell110.forward_loom_braid_bell110 import RECEIVE, SEND
from research.forward_loom_braid.pulse110.forward_loom_braid_pulse110 import station
from research.hidden_tile.holly.hidden_tile_holly import compile_table, packet, word
from research.hidden_tile.holly_home.hidden_tile_holly_home import (
    ARRIVE, FACE, LAND, PATCH, SEND as LAUNCH, clock, load, preload, stock,
)
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary

PERIOD = 69936
DEPTH = 5785
DIST, DATE = 407+9*DEPTH, 351+10*DEPTH
OUTWARD, INWARD = 105007999, 85066
# Decode each outward value, undo the Bell110 permutation, and encode the inward port.
LATCH = (3, 3, 3, 3, 6, 7, 3, 2)


def _block(target, q, width, ticks, backend):
    return preload(target+word(_evolve(q, ticks), width), ticks, (0,), backend)


def _flight(target, backend):
    """Holly Home with an extra 33 sites of eastward travel."""
    f = tuple(LATCH[ARRIVE.index(i)] for i in range(8))
    commands = LAND + tuple(q for qs, _ in compile_table(f) for q in qs)
    y = load(commands, target, backend)
    y = preload(y, 314, clock(), backend)
    rim = tuple(stock(73+11*t-DIST-2)+2*stock(73+11*t-DIST-1) for t in range(101))
    y = preload(y+word(FACE, 426)[:424], DATE, rim, backend)
    plate = "".join(str(stock(73+i)) for i in range(-DIST-2, -29))
    y = preload(y+plate+word(PATCH, 29), 640, (0,), backend)
    return load(LAUNCH, y+"0"*1280, backend)


@lru_cache(maxsize=10)
def tape(laps, target="", backend="auto"):
    if laps < 0:
        raise ValueError("expected a nonnegative lap count")
    y = binary(target)
    for _ in range(laps):
        y = _block(y, SEND, 26, 17, backend)
        y = _block(y, INWARD, 17, 12, backend)
        y = _flight(y, backend)
        y = _block(y, OUTWARD, 28, 18, backend)
        y = _block(y, RECEIVE, 31, 22, backend)
    if len(y) != PERIOD*laps+len(target):
        raise AssertionError("bad tape length")
    return y


def board(laps, d=0, *, target="", east="", right="0", backend="auto"):
    """The only data-dependent cell contains d at site −1."""
    if d not in (0, 1):
        raise ValueError("d must be 0 or 1")
    y = tape(laps, target, backend)
    return Row(y+"0"*8+str(int(d))+binary(east), -9-len(y), right=right)


@dataclass(frozen=True)
class Lap:
    tick: int
    wire: int
    used: int
    vertical: str
    returned: int


def replay(laps=2, d=0, *, flip=(), target="", east="", right="0", backend="auto"):
    """Check raw command, pulse, both interfaces, return and next contact."""
    row = board(laps, d, target=target, east=east, right=right, backend=backend)
    changes = set(flip)
    if not changes.issubset(range(laps)):
        raise ValueError("each flip must name a lap")
    expected = {}
    for k in range(laps):
        t = k*PERIOD
        expected[t, -40, 40] = word(RECEIVE, 31)+"0"*8+str(int(d))
        d = int(d) ^ int(k in changes)
        for i in range(6):
            expected[t+i, -6, 1] = str(int(i == 5 and not d))
        expected[t+22, -46, 36] = word(OUTWARD, 28)+station("001" if d else "010")
        first = packet(7 if d else 4)
        expected[t+40, -28, len(first)] = first
        last = packet(2 if d else 6)
        expected[t+69907, -12, 17+len(last)] = word(INWARD, 17)+last
        expected[t+69919, -26, 34] = word(SEND, 26)+station("111" if d else "001")
        expected[t+PERIOD, -9, 9] = "0"*8+str(d)
    expected[PERIOD*laps, -9-len(target), 9+len(target)] = target+"0"*8+str(int(d))
    probes = sorted(expected)
    name, values = sample(row, probes, backend=backend, flips=[(PERIOD*k, -1) for k in changes])
    cells = dict(zip(probes, values, strict=True))
    for p in probes:
        if cells[p] != expected[p]:
            raise AssertionError((p, cells[p], expected[p]))
    turns = []
    for k in range(laps):
        t = PERIOD*k
        wire = int(cells[t, -40, 40][-1])
        vertical = "".join(cells[t+i, -6, 1] for i in range(6))
        turns.append(Lap(t, wire, wire ^ int(k in changes), vertical,
                         int(cells[t+PERIOD, -9, 9][-1])))
    return name, tuple(turns)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("laps", type=int, nargs="?", default=2)
    parser.add_argument("--bit", type=int, choices=(0, 1), default=0)
    parser.add_argument("--flip", type=int, action="append", default=[])
    args = parser.parse_args()
    print(replay(args.laps, args.bit, flip=args.flip))


if __name__ == "__main__":
    main()
