"""Send a real Rule 110 answer an arbitrary distance west into an armed NAND gate."""
from argparse import ArgumentParser
from dataclasses import dataclass, field
from functools import lru_cache

from research.cyclic.scan_shuttle.cyclic_scan_shuttle import FINAL, PAIRS, RISE, flight, instruction
from research.cyclic.scan_twin.cyclic_scan_twin import commands, control, table, validate
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import SPATIAL, starts
from research.moving_reel.overview.moving_reel import rule
from research.moving_reel.fixed.moving_reel_fixed import CLEAR, COPY, OPEN
from research.moving_reel.station.moving_reel_station import (ANCHOR, CODE, FORWARD, PERIOD, PROMOTE, ROTATE, SENSOR,
                                 SETTLE, START, literal, western)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

FIRST = (5, 8, 221)
CONVERT = (6, 8, 86)
HOP = (4, 6, 29)


def arm(a):
    return 8, 13, 220 if a else 40


def receive(m):
    return 19+4*m


def site(m):
    return 10+2*m


@lru_cache(maxsize=8)
def prepare(m, a, backend):
    """The three source bits do not enter any controller calculation."""
    width = 4*(receive(m)+PERIOD)-SENSOR+2
    tail = western((CLEAR,), backend)[-947:]
    tape = ("10"*(width//2))[:width-947]+tail
    keys = instruction(tuple(CODE[z] for z in table(OPEN)))
    tape = control((SETTLE,), tape, backend)
    tape = flight(112, tape, backend)
    tape = control((RISE, ROTATE, ROTATE), tape, backend)
    tape = preload(tape, 16, tuple(map(int, PAIRS)), backend)+word(FINAL, 22)
    tape = control((FORWARD, PROMOTE, *commands(keys)), tape, backend)
    tape = control((FIRST, CONVERT)+(HOP,)*m+(arm(a),), tape, backend)
    validate(len(tape), width+PERIOD+29+6*m, "western width")
    validate(tape[:3], "010", "uniform western background")
    return tape[2:]


@lru_cache(maxsize=8)
def repeated(m, a, polarity, turns, backend):
    """Materialize the watched turns and an extra turn for the western light cone."""
    tape = western((OPEN if polarity else COPY,)+(COPY,)*turns, backend)
    return control((FIRST, CONVERT)+(HOP,)*m+(arm(a),), tape, backend)


def board(bits, m, a=1, *, east="", right="0", backend="auto", turns=None, polarity=1):
    if len(binary(bits)) != 3 or a not in (0, 1) or m < 0:
        raise ValueError("supply three source bits, an enable bit and a nonnegative distance")
    if turns is not None:
        if turns < 1 or polarity not in (0, 1):
            raise ValueError("supply a positive turn count and binary polarity")
        tape = repeated(m, a, polarity, turns, backend)
        return Row(tape+literal(bits)+binary(east), site(m)-len(tape), right=right)
    if polarity != 1:
        raise ValueError("low polarity requires a recurring receiver")
    tape = prepare(m, a, backend)
    return Row(tape+literal(bits)+binary(east), site(m)-len(tape), left="10", right=right)


@dataclass(frozen=True)
class Trace:
    backend: str
    source: int
    read: int
    nand: int
    events: tuple
    column: str = field(repr=False)


def replay(bits, m, a=1, *, east="", right="0", backend="auto", flip=None,
           turns=None, polarity=1):
    """One unedited orbit unless the diagnostic relay flip is requested."""
    if flip is not None and not 0 <= flip <= m:
        raise ValueError("flip index outside the carrier")
    row = board(bits, m, a, east=east, right=right, backend=backend, turns=turns, polarity=polarity)
    v = rule(*map(int, bits))
    received = v ^ (flip is not None)
    t = receive(m)
    ans = rule(a, 1, received)
    marker = t+ANCHOR
    expected = {(0, site(m)-8): word(FIRST[2], 8)+literal(bits),
                (4, site(m)): str(v),
                (t, 0): literal(f"{a}1{received}"),
                (t+14, -6): str(ans)}
    for k in range(m+1):
        occupied = v ^ (flip is not None and k > flip)
        op = HOP if k < m else arm(a)
        expected[11+4*k, 5+2*(m-k)-op[1]] = word(op[2], op[1])+f"{occupied}11"
    active = bool(a and received == polarity)
    dates = tuple(marker+PERIOD*k for k in range(turns or 1))
    if turns is not None:
        for k in range(turns):
            expected[t+PERIOD*(k+1), 0] = "000" if active else "111"
    points = [(i, SENSOR, 1) for i in range(t+PERIOD*(turns or 1)+129)]
    points.extend((i, j, len(q)) for (i, j), q in expected.items())
    points.extend((date, START, len(SPATIAL)) for date in dates)
    points.sort()
    change = None if flip is None else (11+4*flip, 5+2*(m-flip))
    engine, raw = sample(row, points, backend, flip=change)
    column = []
    for (i, j, _), q in zip(points, raw):
        if j == SENSOR:
            column.append(q)
        elif j == START:
            validate(q == SPATIAL, active, "spatial marker")
        else:
            validate(q, expected[i, j], (i, j))
    events = tuple(starts("".join(column)))
    validate(events, dates if active else (), "unclocked column")
    if turns is None:
        validate(set(column[t+PERIOD:]), {"1"}, "terminal high")
    return Trace(engine, site(m), received, ans, events, "".join(column))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="*", default=["011", "111"])
    parser.add_argument("--hops", type=int, default=1000)
    parser.add_argument("--enable", type=int, default=1)
    parser.add_argument("--flip", type=int)
    parser.add_argument("--repeat", type=int, help="number of turns with repeating receiver")
    parser.add_argument("--polarity", type=int, default=1)
    args = parser.parse_args()
    try:
        for bits in args.bits:
            print(bits, replay(bits, args.hops, args.enable, flip=args.flip,
                               turns=args.repeat, polarity=args.polarity))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
