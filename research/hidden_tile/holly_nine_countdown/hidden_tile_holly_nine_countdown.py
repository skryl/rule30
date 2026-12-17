"""Watch a fixed Rule 30 site lose one high when a ternary register reaches zero."""
from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from pathlib import Path
from re import search

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import stock
from research.hidden_tile.holly_nine_return.hidden_tile_holly_nine_return import (ALTERNATE, ARRIVE, OPS, PERIOD, advance,
                                            board, expand, packet)
from research.general.orbits.orbits import sample

SENSOR = -869
ANCHOR = 952
MARK = ANCHOR+486
START = -4964
CODE = (4, 2, 6, 5, 7, 3, 1, 0, 8)
LOOP = (5, 4, 6, 4, 1)
ROUND = PERIOD*len(LOOP)


def pattern():
    source = (REPO_ROOT/"Rule30"/"HiddenTileHollyNineClimb.lean").read_text()
    phase = int(search(r"def pulse [^\n]+\n\s*(0x[0-9a-f]+)", source)[1], 16)
    return ("".join(str(stock(13+j)) for j in range(-4180, -24))
            + word(0xbbab41, 24) + word(phase, 400))


SPATIAL = pattern()
VERTICAL = "".join("0" if t == 486 else str(stock(13-85+10*t)) for t in range(4096))


def starts(column):
    """Find every full occurrence, including overlaps, without a phase clock."""
    k = column.find(VERTICAL)
    while k >= 0:
        yield k
        k = column.find(VERTICAL, k+1)


@dataclass(frozen=True)
class Trace:
    backend: str
    column: str
    alarm: tuple
    phases: tuple


def scan(program, i, *, following=0, right="0", backend="auto"):
    """Evolve one initial row and collect every tick at the stationary site."""
    program = tuple(program)
    # The sensor is west of the register. A further turn supplies the
    # last 869 cells needed for a complete final sensor period.
    row = board(program+(following,), i, backend=backend, right=right)
    points = [(t, SENSOR, 1) for t in range(PERIOD*len(program))]
    phases = [i]
    expected = []
    for k, op in enumerate(program):
        points.append((k*PERIOD+ANCHOR, START, len(SPATIAL)))
        pre, post = OPS[op]
        j = advance(pre, i)
        if len(expand(pre)) == 5 and j == 0:
            expected.append(k*PERIOD+ANCHOR)
        i = advance(post, (ALTERNATE if op == 8 else ARRIVE)[j])
        phases.append(i)
    points.extend((k*PERIOD, 0, 11) for k in range(len(phases)))
    points.sort()
    actual, values = sample(row, points, backend)
    column = "".join(v for (_, j, _), v in zip(points, values) if j == SENSOR)
    spatial = [t for (t, j, _), v in zip(points, values) if j == START and v == SPATIAL]
    if spatial != expected or list(starts(column)) != expected:
        raise AssertionError((expected, spatial, list(starts(column))))
    for (t, j, _), v in zip(points, values):
        if j == 0 and not v.startswith(packet(phases[t//PERIOD])):
            raise AssertionError((t, v))
    return Trace(actual, column, tuple(expected), tuple(phases))


def replay(d, rounds, *, right="0", backend="auto"):
    """Codes 0 to 7 count down. Code 8 runs without a missing high."""
    if d not in range(9) or rounds < 1:
        raise ValueError("choose a code from 0 to 8 and a positive number of rounds")
    trace = scan(LOOP*rounds, CODE[d], following=LOOP[0], right=right, backend=backend)
    expected = () if d == 8 else tuple(ROUND*k+ANCHOR for k in range(d, rounds))
    if trace.alarm != expected:
        raise AssertionError((expected, trace.alarm))
    for k, phase in enumerate(trace.phases[::len(LOOP)]):
        if phase != CODE[8 if d == 8 else max(0, d-k)]:
            raise AssertionError((k, phase))
    return trace


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("code", type=int, help="0 to 7 count down, 8 runs forever")
    parser.add_argument("--rounds", type=int, default=2)
    args = parser.parse_args()
    try:
        trace = replay(args.code, args.rounds)
    except ValueError as exc:
        parser.error(str(exc))
    print("round    code     tick     high")
    for k, phase in enumerate(trace.phases[:-1:len(LOOP)]):
        tick = ROUND*k+MARK
        print(f"{k:5d} {CODE.index(phase):7d} {tick:8d} {trace.column[tick]:8s}")
    print("alarm starts", trace.alarm)
    print(trace.backend)


if __name__ == "__main__":
    main()
