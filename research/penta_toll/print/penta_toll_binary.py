"""Replay a sequence of 59 individual binary gates per returning turn."""
from functools import lru_cache
from typing import NamedTuple

from research.hidden_tile.holly_home.hidden_tile_holly_home import load
from research.hidden_tile.holly_six.hidden_tile_holly_six import SPATIAL, VERTICAL, positions
from research.general.orbits.orbits import sample
from research.penta.splice.penta_splice import CLOCK, bits
from research.penta_toll.overview.penta_toll import ANCHOR, MARK, PERIOD, PLATE, SENSOR, gate, mapped, put, scan
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import PACKETS, SLOTS
from research.two.five_maps.two_five_maps import codes


def gate_map(mask):
    """Index the four entries by 2*register+literal."""
    return tuple(2 if mask >> i & 1 else 3 for i in (2, 0, 0, 1, 3))


def batch(x, y, mask=6):
    """A two-input truth table and 57 subsequent holds."""
    return ((x, 10), (y, mask))+((0, 12),)*57


def commands(items):
    if len(items) != 59 or any(b not in range(2) or f not in range(16) for b, f in items):
        raise ValueError("expected 59 pairs of a bit and a four-bit truth table")
    return sum((SLOTS[b]+mapped(gate_map(mask)) for b, mask in items), ())+tuple(codes([0]*6))


@lru_cache(maxsize=4)
def western(blocks, backend):
    y = ""
    for items in reversed(blocks):
        y = gate(y, backend)
        for _ in range(3):
            y = load((CLOCK,), y, backend)
            y = put(y, 136166, 18, backend)
        y = load(commands(items), y, backend)
    assert len(y) == PERIOD*len(blocks)
    return y


class Result(NamedTuple):
    backend: str
    states: str
    reports: str
    alarms: tuple


def replay(blocks, initial=0, *, edit=None, backend="auto", right="0"):
    """An edit flips an indicated literal after reading that sample."""
    blocks = tuple(map(tuple, blocks))
    if not blocks or initial not in (0, 1):
        raise ValueError("expected a nonempty sequence of batches and one bit")
    flip = None
    if edit is not None:
        i, j = edit
        if i not in range(len(blocks)) or j not in range(59):
            raise ValueError("invalid slot or input index")
        flip = PERIOD*i+169*j, -78*j-1
    y = western(blocks, backend)
    row = Row(y+bits(PACKETS[3-initial], 8), -len(y), right=right)
    points = [(t, SENSOR, 1) for t in range(PERIOD*len(blocks)+SENSOR+1)]
    for i in range(len(blocks)):
        t = i*PERIOD
        for j in range(59):
            k, a = t+169*j, -78*j
            points.extend([(k, a-1, 9), (k+39, a-18, 8), (k+169, a-78, 8)])
        points.append((t+ANCHOR, PLATE, len(SPATIAL)))
    points.append((PERIOD*len(blocks), 0, 8))
    points.sort(key=lambda point: point[0])
    name, data = sample(row, points, backend, flip=flip)
    column = "".join(s for (_, a, _), s in zip(points, data) if a == SENSOR)
    words = iter(s for (_, a, _), s in zip(points, data) if a != SENSOR)
    d, states, reports, expected = initial, [str(initial)], [], []
    for i, items in enumerate(blocks):
        for j, (b, mask) in enumerate(items):
            assert next(words) == str(b)+bits(PACKETS[3-d], 8)
            b ^= (edit == (i, j))
            pair = next(words)
            assert int(pair[3]) == 1-b and int(pair[4]) == b and int(pair[7]) == (b == d)
            d = mask >> (2*d+b) & 1
            assert next(words) == bits(PACKETS[3-d], 8)
            states.append(str(d))
        assert (next(words) == SPATIAL) == bool(d)
        assert (column[i*PERIOD+MARK] == "0") == bool(d)
        reports.append(str(d))
        if d:
            expected.append(i*PERIOD+ANCHOR)
    assert next(words) == bits(PACKETS[3-d], 8)
    alarms = tuple(positions(column, VERTICAL))
    assert alarms == tuple(expected) == scan(column)
    return Result(name, "".join(states), "".join(reports), alarms)
