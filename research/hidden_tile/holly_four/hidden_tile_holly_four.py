"""Keep four bits in a moving Rule 30 packet, then test a chosen value."""

from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from pathlib import Path
from re import search

from research.hidden_tile.holly.hidden_tile_holly import SPIN, packet, word
from research.hidden_tile.holly_home.hidden_tile_holly_home import PERIOD, load
from research.hidden_tile.holly_six.hidden_tile_holly_six import ANCHOR, MARK, SENSOR, SPATIAL, START, VERTICAL, positions
from research.hidden_tile.holly_tally.hidden_tile_holly_tally import tape
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


@lru_cache(maxsize=1)
def words():
    source = (REPO_ROOT/"Rule30"/"HiddenTileHollyFourCore.lean").read_text()

    def field(name):
        s = search(r"def "+name+r" [^\n]+ := \[([0-9,]+)\]", source)[1]
        return tuple(map(int, s.split(",")))

    widths, shells, codes = map(field, ("span", "shell", "digits"))
    return tuple(word(x, n) for n, x in zip(widths, shells)), codes


@lru_cache(maxsize=48)
def west(n, target, turns, backend):
    steps = (29-words()[1].index(target)) % 16
    program = (431285,)*(16*n+1+steps) + (10809,) + (SPIN,)*4 + (52183,)*(15-steps)
    suffix = tape((0,)*turns, backend)
    return load(program, suffix, backend)


@dataclass(frozen=True)
class Result:
    backend: str
    displays: tuple
    packet: int
    starts: tuple


def replay(value, target, cycles=1, *, flip=False, turns=1, right="0", backend="auto"):
    """The optional flip changes one cell at the initial packet, before running."""
    if value not in range(16) or target not in range(16):
        raise ValueError("expected two integers between 0 and 15")
    if cycles < 0 or turns < 0 or (flip and not cycles):
        raise ValueError("need nonnegative durations and a full cycle for an edit")
    y = west(cycles, target, turns, backend)
    shells, codes = words()
    distance = 96*cycles+126
    duration = 208*cycles+273
    row = Row(y+shells[codes.index(value)], distance-len(y), right=right)
    edit = (0, distance+21) if flip else None
    final = 2 if flip and value == 1 else value
    index = 4 if final == target else 7
    # Window order is stable among samples at a common time.
    points = [(208*k+1, distance+1-96*k, 26) for k in range(int(flip), cycles+1)]
    points.append((duration, 0, 11))
    for k in range(turns):
        base = duration+PERIOD*k
        points.extend([(base+ANCHOR, START, len(SPATIAL)), (base+PERIOD, 0, 11)])
    if turns:
        points.extend((t, SENSOR, 1) for t in range(duration+turns*PERIOD))
        points.sort(key=lambda a: a[0])
    actual, data = sample(row, points, backend, flip=edit)
    column = "".join(w for (_, x, _), w in zip(points, data) if x == SENSOR)
    starts = tuple(positions(column, VERTICAL))
    expected = tuple(duration+PERIOD*k+ANCHOR for k in range(turns) if index == 4)
    if tuple(t for t in starts if cycles <= 79 or t >= duration) != expected:
        raise AssertionError(("unexpected vertical alarm", expected, starts))
    displays = []
    for (t, x, width), w in zip(points, data):
        if width == 26:
            displays.append(int(w[0]+w[6]+w[18]+w[25], 2))
            if displays[-1] != final:
                raise AssertionError(("storage", t, w))
        elif x == 0 and not w.startswith(packet(index)):
            raise AssertionError(("classification", t, w))
        elif x == START and (w == SPATIAL) != (index == 4):
            raise AssertionError(("spatial detector", t))
    for k in range(turns):
        if column[duration+PERIOD*k+MARK] != str(int(index != 4)):
            raise AssertionError(("missing high", k))
    return Result(actual, tuple(displays), index, starts)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("value", type=int)
    parser.add_argument("target", type=int)
    parser.add_argument("--cycles", type=int, default=1)
    parser.add_argument("--turns", type=int, default=1)
    parser.add_argument("--flip", action="store_true")
    args = parser.parse_args()
    try:
        result = replay(**vars(args))
    except ValueError as e:
        parser.error(str(e))
    print(result.backend, "four-bit readings", *(f"{v:04b}" for v in result.displays))
    print("Holly packet", result.packet, "alarm starts", result.starts)


if __name__ == "__main__":
    main()
