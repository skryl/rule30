"""A two-sided Rule 110 update, serialized from the center outward.

Encoding copies old cells only. Read one output on every third turn.
A finite replay samples the interval [-radius, radius).
"""
from argparse import ArgumentParser

from research.forward_loom_braid.scan.forward_loom_braid_scan import board
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def slot(j):
    return -2*j-1 if j < 0 else 2*j


def center(s):
    return -(s//2)-1 if s % 2 else s//2


def address(k):
    return center(k//3)-1+k % 3


def fold(v, radius):
    if radius < 1:
        raise ValueError("expected a positive radius")
    # Last triple fills the final station on the last shift.
    return "".join(str(v[address(k)]) for k in range(6*radius+3))


def install(v, radius, *, west="0", east="0", backend="auto"):
    raw = board(fold(v, radius), backend=backend)
    return Row(raw.data, raw.start, west, east)


def readings(seed, radius, backend="auto"):
    """Return actual output cells in increasing order of Rule 110 site."""
    windows = [(45*s+11, -27*s-1, 1) for s in range(2*radius)]
    name, cells = sample(seed, windows, backend)
    return name, "".join(cells[slot(j)] for j in range(-radius, radius))


def reference(v, j):
    """Independent Rule 110 truth table, used only to check the replay."""
    return "01110110"[4*v[j-1]+2*v[j]+v[j+1]]


def replay(v, radius, *, west="0", east="0", backend="auto"):
    seed = install(v, radius, west=west, east=east, backend=backend)
    name, cells = readings(seed, radius, backend)
    expected = "".join(reference(v, j) for j in range(-radius, radius))
    if cells != expected:
        raise AssertionError("wrong Rule 110 update")
    return name, cells


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="1001110100110101")
    parser.add_argument("--radius", type=int)
    parser.add_argument("--wrap", action="store_true", help="wrap the source word at both ends")
    args = parser.parse_args()
    if not args.bits:
        parser.error("supply a nonempty word")
    m = args.radius if args.radius is not None else (len(args.bits)+1)//2
    if m < 1:
        parser.error("use a positive radius")
    w = args.bits if args.wrap else "0"
    v = Row(args.bits, -(len(args.bits)//2), w[::-1], w)
    name, out = replay(v, m)
    print(f"{name}, sites {-m} through {m-1}, one generation")
    print("in ", "".join(str(v[i]) for i in range(-m, m)))
    print("out", out)
    print("tick   cell   source site   output")
    for s in range(2*m):
        j = center(s)
        print(f"{45*s+11:4} {(-27*s-1):6} {j:12} {out[m+j]:8}")
