"""Test a whole row for disjoint copies of one word with arbitrary zero gaps."""

from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def _find(row, width):
    word = row[:width].ljust(width, "0")
    padded = row.ljust(len(row) + width - 1, "0")
    starts = []
    i = 0
    while i != -1:
        if not padded.startswith(word, i):
            return None
        starts.append(i)
        i = row.find("1", i + width)
    return word, tuple(starts)


def copies(bits, width):
    """Start at the first high. Offsets need not be multiples of width."""
    row = binary(bits).strip("0")
    if width < 2 or not row:
        raise ValueError("need a nonzero row and width at least two")
    return _find(row, width)


def shortest(bits):
    """Greedily test every width below the full occupied span."""
    row = binary(bits).strip("0")
    if not row:
        raise ValueError("need a nonzero row")
    for width in range(2, len(row)):
        result = _find(row, width)
        if result is not None:
            return result
    return row.ljust(2, "0"), (0,)


def replay(seed, times, backend="auto"):
    data = binary(seed).strip("0")
    if not data:
        raise ValueError("need a nonzero seed")
    ticks = sorted(set(times))
    engine, rows = sample(Row(data), [(t, -t, len(data)+2*t) for t in ticks], backend)
    return engine, [(t, row, *shortest(row)) for t, row in zip(ticks, rows)]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("seed", nargs="?", default="1")
    parser.add_argument("--ticks", type=int, nargs="+", default=[1, 3, 7, 8, 16, 17, 64])
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, results = replay(args.seed, args.ticks, args.backend)
    print("runner", engine)
    print("  tick    span   width  starts relative to first high")
    for t, row, word, starts in results:
        print(f"{t:6} {len(row):7} {len(word):7}  {starts}")


if __name__ == "__main__":
    main()
