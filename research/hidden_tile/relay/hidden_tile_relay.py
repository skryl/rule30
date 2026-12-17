"""One ordinary Rule 30 pulse reads a tape of hidden tile pairs."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.overview.hidden_tile import WORDS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def install(word, launch=True):
    if launch not in (0, 1):
        raise ValueError("binary launch required")
    tape = "".join(WORDS[0] + 2 * WORDS[int(b)] for b in reversed(binary(word)))
    header = WORDS[0] * 4
    patch = tape + header[:89] + str(int(launch)) + header[90:]
    return Row(patch, -len(tape), WORDS[0][::-1], WORDS[0])


@dataclass(frozen=True)
class Passage:
    tick: int
    site: int
    first: int
    second: int


def read(word, launch=True, extra=2, backend="auto", *, diagnostic=False, scalar=False):
    """Read two ordinary cells on each passage. Each edit starts a new run."""
    if extra < 0 or len(word) + extra < 1:
        raise ValueError("supply a positive sample count")
    row = install(word, launch)
    windows = []
    for i in range(len(word) + extra):
        t, j = 68 * (i + 1) + 24, 74 - 10 * i
        windows.extend(((t, j, 1), (t + 10, j - 3, 1)))
    name, data = sample(row, windows, backend)
    if scalar:
        want = dict(zip((t for t, _, _ in windows), zip(windows, data), strict=True))
        lo, hi = windows[-1][1], windows[0][1]
        for t, cells in enumerate(row.cone(lo, hi, windows[-1][0])):
            if t in want:
                (_, j, _), value = want[t]
                if cells[j - lo] != int(value):
                    raise AssertionError(("independent cone", t, j))
    records = []
    for i, b in enumerate(word + extra * "0"):
        t, j, _ = windows[2 * i]
        first, second = map(int, data[2 * i:2 * i + 2])
        expect = int(b) & int(launch)
        if (first, second) != (expect, expect):
            raise AssertionError(("ordinary", i, first, second, expect))
        records.append(Passage(t, j, first, second))
        if diagnostic and launch:
            # A one-cell change in an independent copy at the first sample.
            _, (edited,) = sample(row, [windows[2 * i + 1]], backend, flip=(t, j))
            if int(edited) != (int(b) & (first ^ 1)):
                raise AssertionError(("diagnostic", i, first, edited))
    return name, records


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="1011001")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--extra", type=int, default=2)
    parser.add_argument("--diagnostic", action="store_true")
    parser.add_argument("--scalar", action="store_true")
    args = parser.parse_args()
    for state in (False, True):
        runner, readings = read(args.word, state, args.extra, args.backend,
                                diagnostic=args.diagnostic, scalar=args.scalar)
        print(runner, "launch", int(state), "samples", len(readings),
              "last tick", readings[-1].tick + 10)
        print("first ", "".join(str(r.first) for r in readings))
        print("second", "".join(str(r.second) for r in readings))
