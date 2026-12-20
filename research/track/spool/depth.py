"""Finite replay of the logical banks used in TrackSpoolDevice.

The power-tower physical clock is never simulated here. A separate
direct test exercises the six-tick physical gate on literal cells.
"""
from argparse import ArgumentParser

from research.track.spool.track_spool import X, epoch
from research.track.spool.window import ANCHOR, initial


def clock_index(n, y):
    return 24*n - 1 if y else 12*n


def rank(n, y, i, r):
    if y:
        return 13*n+i if r == 0 else 20*n+4*i+r-1
    return 12*n if 2*i+r+1 == 2*n else 10*n+2*i+r


def inverse(n, y, i):
    if not y:
        return 10*n + i
    return (16 if i % 2 == 0 else 20)*n + i//2


def layout(n, m, y):
    """Entries name the rail, its rank and its bit index in a section."""
    for i in range(n):
        positions = (2, 14, 23, 30, 39) if y else (0, 9)
        yield (48 if y else 16), [(True, rank(n, y, i, r), j)
                                  for r, j in enumerate(positions)]
    for i in range(m):
        yield (12 if y else 8), [(False, inverse(n, y, i), 2 if y else 0)]


def measure(bits, d, k, y):
    """Read conditional sites using the dual-rail values from Front.copies."""
    n = 1 << (d+k)
    m = 1 << (d+1-k)
    sections = list(layout(n, m, y))
    result = []
    for bit in bits:
        for width, marks in sections:
            cells = ["0"] * width
            for positive, _, j in marks:
                cells[j] = str(int(positive == (bit == "1")))
            if "1" in cells:
                result.append("".join(cells))
    return "".join(result), 4


def trial(bits, depth):
    if depth < 0 or any(b not in "01" for b in bits):
        raise ValueError("Use a nonnegative depth and a binary word.")
    tape = "".join((X[0] + X[int(b)]) * (1 << depth) for b in bits)
    phase = 4
    for e in range(2*depth+4):
        k, y = divmod(e, 2)
        got = measure(bits, depth, k, y)
        if got != (tape, phase):
            raise AssertionError((e, got, (tape, phase)))
        yield e, clock_index(1 << (depth+k), y), tape, phase
        tape, phase = epoch(tape, phase)


def spill(bits, depth):
    """Compare one further turn using the parity of earlier singletons."""
    n = 1 << (2*depth+1)
    phase = 4
    letters = []
    for bit in bits:
        if bit == "0":
            if phase == 0:
                letters.append(X[0])
            phase = 4 - phase
        else:
            letters.append("".join(X)*(2*n) if phase == 4 else X[0]*n)
    return "".join(letters), phase


def gates(bits):
    """Literal R30. Setting only the leading cell every six ticks regenerates both rails."""
    row = initial("01", turns=2+len(bits)//30)
    origin = ANCHOR
    for bit in bits:
        row = row.set(origin - 2, int(bit))
        row = row.run(6)
        origin -= 2
        yield row[origin-2], row[origin+1]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("depth", type=int, choices=range(7))
    args = parser.parse_args()
    print("Logical banks checked against cyclic tag pops. Clock indices are symbolic.")
    for e, stamp_index, tape, phase in trial(args.bits, args.depth):
        print(f"pass {e:2}   stamp({stamp_index})   phase {phase}   {len(tape):6} bits")
    print("Six-tick physical gate edits, separate from the logical replay")
    print(" ".join(f"{a}{b}" for a, b in gates(args.bits)))


if __name__ == "__main__":
    main()
