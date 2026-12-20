"""Observe a 47-tick stationary XNOR and the two relay timings on a zero leader."""

from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


TILE = tuple(f"{p:026b}"[::-1] for p in (0x275AC9B, 0x10DAC9B))
TAPS = (
    (86, -3), (80, -1), (83, -1), (83, 0),
    (82, -1), (84, 0), (80, 0), (82, 0),
    (81, -1), (80, 1), (81, -2), (87, -2),
    (84, -1), (81, 1), (81, 0), (80, -2),
)


def install(a, c, word=""):
    """Single A switch at site 13, then C and the data blocks to its west."""
    if a not in (0, 1) or c not in (0, 1):
        raise ValueError("two binary inputs required")
    data = str(int(c)) + binary(word)
    tape = "".join(TILE[0] + 2*TILE[int(v)] for v in reversed(data))
    header = f"{0x5B5675AC9B ^ ((1-a) << 13):044b}"[::-1]
    return Row(tape+header, -len(tape), TILE[0][::-1], "0")


def stationary(a, c, word="", backend="auto"):
    windows = [(0, 13, 1), (10, 9, 1), (13, 10, 1), (37, 10, 1), (47, 13, 1)]
    name, bits = sample(install(a, c, word), windows, backend)
    return name, "".join(bits)


def panels(a, word, extra=0, backend="auto"):
    """Read all 16 functions at the same 16 sites and times on either route."""
    count = len(word)+extra
    if count < 1 or extra < 0:
        raise ValueError("require at least one panel and nonnegative extra length")
    cells = [(80+68*n+d, -3-10*n, 5) for n in range(count) for d in range(8)]
    name, fields = sample(install(a, 0, word), cells, backend)
    return name, ["".join(fields[8*n+t-80][p+3] for t, p in TAPS) for n in range(count)]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("address", type=int, choices=(0, 1))
    parser.add_argument("word")
    args = parser.parse_args()
    backend, rows = panels(args.address, args.word)
    print(backend, "all functions from constant 0 to constant 1")
    for i, (b, row) in enumerate(zip(args.word, rows, strict=True)):
        print(f"tick {80+68*i:5d}  site {-10*i:4d}  A={args.address} B={b}   {row}")
