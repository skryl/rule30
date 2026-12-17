"""Observe the first cycles of a recurring Rule 30 comparison station."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.balance.hidden_tile_balance import MARKER as NARROW
from research.hidden_tile.curtain.hidden_tile_curtain import MARKER, install
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary

PERIOD = 84665
DECOY = 77888
IDLE = "0101"


@dataclass(frozen=True)
class Result:
    horizon: int
    narrow_through_first: tuple[int, ...]
    first: int | None


def replay(words, *, backend="auto"):
    """Continue with 0101 forever. The extra query gives an exact finite preview."""
    words = list(words)
    if any(len(binary(w)) != 4 for w in words):
        raise ValueError("each comparison must have four bits")
    row = install([(w, 2) for w in words + [IDLE]])
    horizon = PERIOD * len(words)
    # Count only after installation. These predictions are independent of
    # the physical detector checks on the ordinary orbit.
    scheduled = None
    required = []
    for j, word in enumerate(words):
        h = word.count("1")
        if h < 2:
            scheduled = PERIOD * j + 49436 + 1326 * h
            break
        required.append(PERIOD * j + DECOY)
    windows = [(t, -170, 171) for t in range(horizon + 1)]
    name, data = sample(row, windows, backend)
    first = next((i for i, w in enumerate(data) if w == MARKER), None)
    if first != scheduled:
        raise AssertionError(("wrong first alarm", first, scheduled))
    stop = horizon if first is None else first
    narrow = tuple(t for t in range(stop + 1) if data[t].endswith(NARROW))
    if not set(required).issubset(narrow):
        raise AssertionError(("missing recurring pulse", narrow, required))
    return name, Result(horizon, narrow, first)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("words", nargs="+", metavar="FOURBITS")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(*replay(args.words, backend=args.backend))
