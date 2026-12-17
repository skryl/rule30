"""Replay one-site delayed feedback on a short program of returning Toll cards."""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.hidden_tile.holly_home.hidden_tile_holly_home import load
from research.hidden_tile.holly_six.hidden_tile_holly_six import SPATIAL, VERTICAL, positions
from research.general.orbits.orbits import sample
from research.penta.splice.penta_splice import CLOCK, bits
from research.penta_toll.overview.penta_toll import ANCHOR, MARK, PERIOD, PLATE, SENSOR, gate, mapped, put, scan
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import MAPS as ASK, PACKETS, SLOTS
from research.two.five_maps.two_five_maps import MAPS, codes

# Index 2*q+b denotes incoming phase q, operand b.
ADDR = {"entry": (0, 0, 1, 1), "report": (0, 2, 1, 3), "low": (0, 4, 1, 3),
        "high": (0, 3, 1, 4), "quiet": (0, 3, 1, 4)}
MUTE = (148921, CLOCK, CLOCK, CLOCK)
IMAGE = (2, 3, 0, 1, 0)


def header(mode, bit):
    if mode == "quiet":
        return MUTE + SLOTS[0] + tuple(codes([0]))
    return SLOTS[bit]+tuple(codes([0]*3))


def pin(mode, i):
    return (i & 1) if mode == "entry" else 0


def tap(mode, i):
    return int((mode, i) in (("low", 1), ("high", 3)))


def image(mode, i):
    s = ADDR[mode][i]
    if mode == "quiet":
        s = IMAGE[s]
    return MAPS[0][ASK[pin(mode, i)][s]]


def commands(mode, destination, bit):
    if len(destination) != 4 or any(q not in range(5) for q in destination):
        raise ValueError("expected four destination states in 0 through 4")
    if bit not in (0, 1) or bit and mode != "entry":
        raise ValueError("only entry cards can hold a high input")
    labels = tuple(image(mode, i) for i in range(4))
    assert len(set(labels)) == 4
    table = tuple(destination[labels.index(s) if s in labels else 3] for s in range(5))
    return header(mode, bit) + mapped(table) + 76*mapped(range(5))


def program(bit):
    """Five test cards. The same raw transmission may be connected or dropped."""
    return (("entry", ADDR["low"], bit), ("low", (0,)*4, 0),
            ("entry", (4,)*4, 0), ("quiet", (0,)*4, 0),
            ("entry", ADDR["report"], 0))


@lru_cache(maxsize=4)
def western(cards, backend):
    y = ""
    for card in reversed(cards):
        y = gate(y, backend)
        for _ in range(3):
            y = load((CLOCK,), y, backend)
            y = put(y, 136166, 18, backend)
        y = load(commands(*card), y, backend)
    assert len(y) == PERIOD*len(cards)
    return y


class Result(NamedTuple):
    backend: str
    pins: str
    echoes: str
    flips: tuple
    alarms: tuple


def replay(bit=1, *, disconnect=False, backend="auto", right="0"):
    """D=2, N=1 for a test program. The full universal width is much larger."""
    cards = program(bit)
    y = western(cards, backend)
    row = Row(y+bits(PACKETS[0], 8), -len(y), right=right)
    # The only arrivals in this prefix are turns 2 and 4, from 0 and 1.
    # Both taps can be recorded before the earliest possible delivery.
    due = [(2*(k+1), k) for k in range(len(cards)) if 2*(k+1) < len(cards)]
    _, taps = sample(row, [(PERIOD*k+8, -1, 1) for _, k in due], backend)
    flips = tuple((PERIOD*j, -1) for (j, _), t in zip(due, taps) if t == "1" and not disconnect)
    points = [(t, SENSOR, 1) for t in range(PERIOD*len(cards)+SENSOR+1)]
    for i in range(len(cards)):
        t = PERIOD*i
        points.extend([(t, -1, 9), (t+8, -1, 1), (t+ANCHOR, PLATE, len(SPATIAL))])
    points.append((PERIOD*len(cards), 0, 8))
    points.sort()
    name, data = sample(row, points, backend, flips=flips)
    column = "".join(s for (_, a, _), s in zip(points, data) if a == SENSOR)
    words = iter(s for (_, a, _), s in zip(points, data) if a != SENSOR)
    state, expected, pins, echoes = 0, [], "", ""
    for i, (mode, dest, level) in enumerate(cards):
        # The sampler returns the value before an optional flip.
        assert next(words) == str(level)+bits(PACKETS[state], 8)
        value = level ^ ((PERIOD*i, -1) in flips)
        index, = (r for r in range(4) if ADDR[mode][r] == state and pin(mode, r) == value)
        echo = next(words)
        assert echo == str(tap(mode, index))
        pins += str(value)
        echoes += echo
        state = dest[index]
        assert (next(words) == SPATIAL) == (state == 2)
        assert (column[PERIOD*i+MARK] == "0") == (state == 2)
        if state == 2:
            expected.append(PERIOD*i+ANCHOR)
    assert next(words) == bits(PACKETS[state], 8)
    assert taps == [echoes[k] for _, k in due]
    alarms = tuple(positions(column, VERTICAL))
    assert alarms == scan(column) == tuple(expected)
    return Result(name, pins, echoes, flips, alarms)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bit", type=int, choices=(0, 1))
    parser.add_argument("--disconnect", action="store_true")
    args = parser.parse_args()
    print(replay(args.bit, disconnect=args.disconnect))
