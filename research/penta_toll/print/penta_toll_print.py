"""Read three raw Slant sweeps and every mismatch on one returning orbit."""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.hidden_tile.holly_home.hidden_tile_holly_home import load
from research.hidden_tile.holly_six.hidden_tile_holly_six import SPATIAL, VERTICAL, positions
from research.general.orbits.orbits import sample
from research.penta.difference.penta_difference import FINISH, source
from research.penta.slant.penta_slant import TABLE
from research.penta.splice.penta_splice import CLOCK, bits
from research.penta.splice_signal.penta_splice_signal import KEY, REST
from research.penta_toll.overview.penta_toll import ANCHOR, MARK, PERIOD, PLATE, SENSOR, gate, mapped, put, scan
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import PACKETS, SLOTS
from research.two.five_maps.two_five_maps import MAPS, codes

MASKS = (0, 15, 15, 15, 15, 0, 0, 12, 0, 5, 0, 15, 15, 0, 15, 0, 15, 15, 15, 0, 0, 3, 0, 10,
         0, 15, 0, 0, 15, 0, 0, 2, 9, 6, 9, 6, 9, 4, 2, 9, 4, 0,
         0, 15, 0, 9, 0, 9, 6, 9, 0, 0, 15, 0, 6, 6, 6, 9, 15, 9, 9, 9)
KEYS = (0, 0, 0, 5, 0, 5, 5, 2, 0, 5, 5, 2, 5, 2, 2, 2)
ORDER = ((0, 1, 3, 4), (2, 0, 1, 3), (0, 2, 1, 3), (3, 4, 0, 1),
         (0, 1, 2, 3), (3, 0, 4, 1), (0, 3, 4, 1), (0, 1, 3, 2),
         (0, 1, 3, 2), (3, 0, 1, 4), (0, 3, 1, 4), (0, 1, 2, 3),
         (0, 1, 3, 4), (0, 2, 1, 3), (2, 0, 1, 3), (0, 1, 3, 4))
FINAL = "010010010010010010010010100100100100"
LAST = "010010010010100100"
FOOTER = tuple(15*int(v) for v in FINISH+FINAL)
TAIL = tuple(15*int(v) for v in LAST.ljust(62, "0"))
RETAIN = (3, 3, 3, 2, 2)
FINISH_MAP = tuple(2 if v & 32 else 3 for v in PACKETS)


def rename(labels, images):
    return tuple(images[labels.index(s) if s in labels else 3] for s in range(5))


def program(x, y, masks, flag):
    """The data x and y appear in just the two raw ask commands."""
    q = list(SLOTS[x]+mapped(RETAIN)+SLOTS[y])
    labels = (1, 3, 0, 4)
    for m in masks:
        order, key = ORDER[m], KEYS[m]
        q.extend(mapped(rename(labels, order)))
        q.extend(codes([key]))
        labels = tuple(MAPS[key][s] for s in order)
        assert len(set(labels)) == 4
    values = tuple(3+((flag >> j) & 1) for j in range(4))
    q.extend(mapped(rename(labels, values)))
    assert len(q) == 770
    return tuple(q)


def records(u, v):
    w = source(u, v)
    for i in range(len(u)):
        yield int(w[24*i+7]), int(w[24*i+23]), MASKS, 6
    yield 0, 0, FOOTER, 0
    yield 0, 0, TAIL, 0


@lru_cache(maxsize=5)
def western(inputs, backend):
    y = ""
    for item in reversed(inputs):
        y = gate(y, backend)
        y = load((REST[0], CLOCK, CLOCK)+mapped(FINISH_MAP), y, backend)
        y = put(y, KEY[0]+(2 << 16), 18, backend)[:-2]
        y = load(program(*item)+(CLOCK,), y, backend)
    assert len(y) == PERIOD*len(inputs)
    return y


class Result(NamedTuple):
    backend: str
    sweeps: tuple
    wires: str
    alarms: tuple


def change(edit, n):
    if edit is None:
        return None
    i, kind = edit
    if i not in range(n) or kind not in ("x", "y", "wire"):
        raise ValueError("expected a record index and x, y or wire")
    date, site = {"x": (0, -1), "y": (169, -79), "wire": (10023, -4624)}[kind]
    return i*PERIOD+date, site


def replay(u, v, *, edit=None, backend="auto", right="0"):
    """Check every available one-site window. An edit flips just one cell."""
    inputs = tuple(records(u, v))
    n = len(u)
    flip = change(edit, n)
    tape = western(inputs, backend)
    row = Row(tape+bits(PACKETS[3], 8), -len(tape), right=right)
    points = [(t, SENSOR, 1) for t in range(PERIOD*len(inputs)+SENSOR+1)]
    for i in range(len(inputs)):
        t = i*PERIOD
        points.extend([(t, -1, 1), (t+169, -79, 1), (t+169, -75, 1)])
        points.extend((t+343+156*k, -155-72*k, 1) for k in range(62))
        points.extend([(t+10010, -4613, 1), (t+10023, -4624, 1), (t+10075, -4642, 1),
                       (t+ANCHOR, PLATE, len(SPATIAL))])
    points.append((len(inputs)*PERIOD, 0, 8))
    points.sort()
    name, data = sample(row, points, backend, flip=flip)
    column = "".join(s for (_, a, _), s in zip(points, data) if a == SENSOR)
    reads = [s for (_, a, _), s in zip(points, data) if a != SENSOR]
    expected, books, wires = [], [], []
    left, right_bits = [], []
    for i, (x, y, masks, flag) in enumerate(inputs):
        t = i*PERIOD
        section = reads[69*i:69*i+69]
        assert section[:2] == [str(x), str(y)]
        x ^= (edit == (i, "x"))
        y ^= (edit == (i, "y"))
        assert int(section[2]) == x
        if i < n:
            left.append(str(x))
            right_bits.append(str(y))
        vector = "".join(section[3:65])
        books.append(vector)
        address = 2*x+y
        assert vector == "".join(str(m >> address & 1) for m in masks)
        original = flag >> address & 1
        wire = original ^ (edit == (i, "wire"))
        assert section[65:68] == [str(original), str(original), str(wire)]
        assert (section[68] == SPATIAL) == bool(wire)
        assert (column[t+MARK] == "0") == bool(wire)
        if wire:
            expected.append(t+ANCHOR)
        wires.append(str(wire))
    assert reads[-1] == bits(PACKETS[3], 8)
    alarms = tuple(positions(column, VERTICAL))
    assert alarms == tuple(expected) == scan(column)

    # Reconstruct raw source generations from observed digits only.
    s0 = "".join(b[:24] for b in books[:n])+books[n][:26]
    s1 = "".join(b[24:42] for b in books[:n])+books[n][26:]
    s2 = "".join(b[42:50 if b[33] == "1" else 52] for b in books[:n])+books[n+1][:18]
    assert s0 == source("".join(left), "".join(right_bits))
    steps = list(TABLE.states(s0, len(s0)+len(s1)))
    assert steps[len(s0)][1] == s1 and steps[-1][1] == s2
    for i in range(n):
        assert steps[len(s0)+18*i+9][1][0] == books[i][33]
        assert (books[i][33] != wires[i]) == (edit == (i, "wire"))
    return Result(name, (s0, s1, s2), "".join(wires[:n]), alarms)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("left")
    parser.add_argument("right")
    parser.add_argument("--edit", nargs=2, metavar=("INDEX", "PIN"))
    args = parser.parse_args()
    edit = None if not args.edit else (int(args.edit[0]), args.edit[1])
    print(replay(args.left, args.right, edit=edit))


if __name__ == "__main__":
    main()
