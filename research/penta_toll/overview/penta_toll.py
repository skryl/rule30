"""Replay a repeating complementary-pair tag source on the Toll receiver."""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.compass.four_signed.compass_four_signed import inverse
from research.hidden_tile.holly.hidden_tile_holly import packet
from research.hidden_tile.holly_home.hidden_tile_holly_home import (
    DATE, DIST, FACE, LAND, PATCH, PERIOD, SEND, clock, load, preload, stock, word,
)
from research.hidden_tile.holly_six.hidden_tile_holly_six import SPATIAL, START, VERTICAL, positions
from research.general.orbits.orbits import sample
from research.penta.splice.penta_splice import CLOCK, bits
from research.penta.splice_bell.penta_splice_bell import pair
from research.penta.splice_signal.penta_splice_signal import KEY, REST, action, before, outcome, table
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two.five_maps.two_five_maps import codes, compile_map

SEAT = (3, 2, 4, 7, 6)
ANCHOR = 11235
MARK = 11561
SENSOR = -5590
PLATE = START-4740
EXTRA = (0, 3, 3, 3, 0, 0, 0, 0, 0, 1, 0, 6, 1, 0, 0, 2,
         2, 2, 4, 2, 1, 0, 1, 0, 0, 5, 0, 0, 0, 1, 1)
PROBES = tuple(range(319, 327))+tuple(31+570*j+v for j, v in enumerate(EXTRA))


def mapped(f):
    return tuple(codes(compile_map(f)))


def flight(future, backend):
    target = load(LAND+(317125, 140453), future, backend)
    y = preload(target, 314, clock(), backend)
    rim = tuple(stock(73+11*t-DIST-2)+2*stock(73+11*t-DIST-1) for t in range(101))
    y = preload(y+word(FACE, 426)[:424], DATE, rim, backend)
    plate = "".join(str(stock(73+i)) for i in range(-DIST-2, -29))
    y = preload(y+plate+word(PATCH, 29), 640, (0,), backend)
    return load(SEND, y+"0"*1280, backend)


def put(tape, q, width, backend):
    return inverse(13, tape+bits(_evolve(q, 13), width), backend)


def gate(future, backend):
    target = load((327684,)*4, flight(future, backend), backend)
    return put(target, 1120577, 22, backend)


@lru_cache(maxsize=8)
def western(program, test, turns, backend):
    """Only the first 'turns' slots of the western half-line are needed."""
    if not program or turns <= 0 or test not in range(16):
        raise ValueError("expected a nonempty table, four-bit test and positive turn count")
    if any(p not in (0, 1) or b not in (0, 1) for p, b in program):
        raise ValueError("each table entry must be a mode and an operand bit")
    pad = 76*mapped(range(5))
    y = ""
    for i in reversed(range(turns)):
        p, b = program[i % len(program)]
        y = gate(y, backend)
        y = load((REST[b], CLOCK, CLOCK)+mapped(action(test, p, 0))+pad, y, backend)
        y = put(y, KEY[b]+(2 << 16), 18, backend)[:-2]
        y = load(mapped((0, 1, 2-b, 3, 4))+(CLOCK+(b << 18),), y, backend)
    assert len(y) == PERIOD*turns
    return y


def scan(column):
    """Search all complete windows. The sparse scan uses just 39 taps."""
    candidates = positions(column, VERTICAL[319:327])
    return tuple(t-319 for t in candidates
                 if 319 <= t < len(column)-max(PROBES)+319
                 and all(column[t-319+u] == "1" for u in PROBES[8:]))


class Result(NamedTuple):
    backend: str
    states: tuple
    wires: tuple
    empty_step: int | None
    alarms: tuple


def replay(program, d, turns, test=8, *, edit=None, backend="auto", right="0"):
    """The optional flip is applied after the generated wire observation."""
    if d not in (0, 1) or (edit is not None and edit not in range(turns)):
        raise ValueError("expected an input bit and an optional in-range edit")
    program = tuple(program)
    y = western(program, test, turns, backend)
    x = Row(y+bits(PACKETS[3+d], 8), -len(y), right=right)
    # The leftmost sampled ray is -PERIOD*turns, the start of y.
    points = [(t, SENSOR, 1) for t in range(PERIOD*turns+SENSOR+1)]
    for k in range(turns):
        t = PERIOD*k
        points.extend([(t, 0, 8), (t+1, 6, 1), (t+130, -61, 9), (t+143, -82, 19),
                       (t+195, -87, 8), (t+10270, -4740, 11), (t+ANCHOR, PLATE, len(SPATIAL))])
    points.append((PERIOD*turns, 0, 8))
    points.sort()
    flip = None if edit is None else (PERIOD*edit+143, -64)
    name, data = sample(x, points, backend, flip=flip)
    column = "".join(v for (_, a, _), v in zip(points, data) if a == SENSOR)
    reads = [v for (_, a, _), v in zip(points, data) if a != SENSOR]
    states, wires, expected = [d], [], []
    rules, w, empty = table(program, test), pair(d), None
    for i in range(turns):
        p, b = program[i % len(program)]
        start, odd, port, cmd, pulse, launch, panel = reads[7*i:7*i+7]
        assert start == bits(PACKETS[before(0, d)], 8)
        assert port == str(b)+bits(PACKETS[before(b, d)], 8)
        raw = 0 if d is None else b | d
        assert cmd == bits(KEY[b]+(2 << 16)+(raw << 18), 19)
        if d is None:
            if edit == i:
                raise ValueError("the intervention requires a live wire")
            assert not w
            c = None
        else:
            c = raw ^ (i == edit)
            d = outcome(test, p, c)
            for j, head in enumerate((start[7], odd)):
                assert head == w[0]
                app = rules[(2*i+j) % len(rules)]
                if i == edit:
                    app = "" if d is None else pair(d)
                w = w[1:]+(app if head == "1" else "")
            assert w == ("" if d is None else pair(d))
            if not w:
                empty = 2*(i+1)
        assert pulse == bits(PACKETS[4 if c is None else 2+c], 8)
        assert launch.startswith(packet(SEAT[before(0, d)]))
        assert (panel == SPATIAL) == (d is None)
        assert (column[i*PERIOD+MARK] == "0") == (d is None)
        if d is None:
            expected.append(i*PERIOD+ANCHOR)
        states.append(d)
        wires.append(c)
    assert reads[-1] == bits(PACKETS[before(0, d)], 8)
    alarms = tuple(positions(column, VERTICAL))
    assert alarms == tuple(expected) == scan(column)
    return Result(name, tuple(states), tuple(wires), empty, alarms)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bit", type=int)
    parser.add_argument("turns", type=int)
    parser.add_argument("program", nargs="+", help="pairs of mode and operand bits")
    parser.add_argument("--edit", type=int, help="flip a generated bit on this turn")
    parser.add_argument("--test", type=int, default=8, help="truth table in 0 through 15")
    args = parser.parse_args()
    program = tuple(tuple(map(int, s)) for s in args.program)
    print(replay(program, args.bit, args.turns, args.test, edit=args.edit))


if __name__ == "__main__":
    main()
