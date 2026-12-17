"""A single pair of periodic tails for Holly's bounded feedback runs."""

from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly_bridge.hidden_tile_holly_bridge import (
    ANCHOR, CROSS, DELAY, MARK, PERIOD, SENSOR, SPATIAL, SPIN, START, VERTICAL,
    commands, load, positions, seed, source, turn, word,
)
from research.hidden_tile.holly_serial.hidden_tile_holly_serial import FINAL, START as WIDE, WEST, WORD, terminal
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def horizon(blocks, extra):
    if extra < 0:
        raise ValueError("negative extra turns")
    return len(seed("00", blocks))+4+extra


def boundary(turns):
    t = DELAY+ANCHOR+turns*PERIOD
    return -963+10*t-101*(t//5)


@lru_cache(maxsize=2)
def prefix(blocks, extra, backend, full):
    n = horizon(blocks, extra)
    start = boundary(n)
    last = DELAY+ANCHOR+n*PERIOD
    width = 72-start+101 if full else 72+last+len(WORD)+202-SENSOR
    y = terminal(width-n*PERIOD-228, backend)
    for f in reversed(commands(blocks, n)):
        y = turn(f, y, backend)
    y = load((SPIN,)*12, y, backend)
    if full:
        if y[:101] != WEST[::-1] or len(y) != width:
            raise AssertionError("western phase")
        y = y[101:]
    return y


def _row(pair, blocks, extra, backend, full):
    a, b = map(int, seed(pair, blocks)[:2])
    y = prefix(blocks, extra, backend, full)
    return Row(y+word(2877+2*a+64*b, 12), 72-len(y), WEST, "0")


def board(pair, blocks, extra=0, backend="auto"):
    return _row(pair, blocks, extra, backend, True)


@dataclass(frozen=True)
class Trace:
    backend: str
    sensor: str
    marks: tuple[int, ...]
    alarms: tuple[int, ...]


def replay(pair, blocks, extra=0, backend="auto", *, flip=None, full=False):
    """Compare every complete one-column window to the source's empty dates."""
    row = _row(pair, blocks, extra, backend, full)
    n = horizon(blocks, extra)
    last = DELAY+ANCHOR+n*PERIOD
    end = last+len(WORD)+202
    windows = [(t, SENSOR, 1) for t in range(end)]
    windows.extend((DELAY+ANCHOR+k*PERIOD, WIDE, len(FINAL)) for k in range(n+1))
    windows.sort(key=lambda w: w[0])
    edit = None
    if flip is not None:
        if pair != "11" or flip not in range(len(blocks)):
            raise ValueError("choose a reached old block on input 11")
        edit = (DELAY+(2+3*flip)*PERIOD+CROSS+13, 2375)
    name, values = sample(row, windows, backend, flip=edit)
    column = "".join(v for v in values if len(v) == 1)
    panels = [v for v in values if len(v) != 1]
    expected = pair if not edit else ("01", "10")[int(blocks[flip])]
    tapes = source(expected, blocks, n)
    for k, (w, panel) in enumerate(zip(tapes, panels)):
        if (panel[START-WIDE:] == SPATIAL) != (w == ""):
            raise AssertionError(("mark", k))
        if (panel == FINAL) != (w == "" and k == n):
            raise AssertionError(("final", k))
        if column[DELAY+k*PERIOD+MARK] != str(int(bool(w))):
            raise AssertionError(("clock", k))
    marks = tuple(positions(column, VERTICAL))
    alarms = tuple(positions(column, WORD))
    if marks != tuple(DELAY+k*PERIOD+ANCHOR for k, w in enumerate(tapes) if not w):
        raise AssertionError(("short word", marks))
    if alarms != ((last,) if expected != "11" else ()):
        raise AssertionError(("final word", alarms))
    if column[last+327:-101] != column[last+428:]:
        raise AssertionError("loss of periodicity")
    return Trace(name, column, marks, alarms)


def main():
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pair", choices=("00", "01", "10", "11"))
    parser.add_argument("blocks", help="binary list of older block choices")
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--flip", type=int)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    out = replay(args.pair, args.blocks, args.extra, flip=args.flip, full=args.full)
    print(out.backend, "one orbit")
    print("Empty signals", out.marks)
    print("Final signal", out.alarms)


if __name__ == "__main__":
    main()
