"""Two complete Rule 110 updates serialized by the Rule 30 Duplex circuit."""
from argparse import ArgumentParser

from research.forward_loom_braid.duplex.forward_loom_braid_duplex import board
from research.forward_loom_braid.scan_fold.forward_loom_braid_scan_fold import center, reference, slot
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def source(v, count):
    """Copy unprocessed bits of the original logical row."""
    if count < 1:
        raise ValueError("use a positive cell count")
    return "".join(str(v[center(k//5)-2+k % 5]) for k in range(5*count))


def install(v, count, *, west="0", east="0", backend="auto"):
    x = board(source(v, count), backend=backend)
    return Row(x.data, x.start, west, east)


def read(row, count, backend="auto"):
    windows = [(60*s+d, -45*s-28, 1) for s in range(count) for d in (50, 57)]
    name, cells = sample(row, windows, backend)
    indices = [slot(i-count//2) for i in range(count)]
    return name, *("".join(str(1-int(cells[2*s+d])) for s in indices) for d in (0, 1))


def replay(v, count, *, west="0", east="0", backend="auto"):
    """Read both rows before comparing against the separate reference."""
    row = install(v, count, west=west, east=east, backend=backend)
    name, first, second = read(row, count, backend)
    a = -(count//2)
    layer = Row("".join(reference(v, j) for j in range(a-1, a+count+1)), a-1)
    if first != layer.data[1:-1] or second != "".join(
            reference(layer, j) for j in range(a, a+count)):
        raise AssertionError("incorrect two-generation replay")
    return name, first, second


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="1001110100110101")
    parser.add_argument("--wrap", action="store_true", help="wrap the source word")
    args = parser.parse_args()
    n = len(args.bits)
    if not n:
        parser.error("supply a nonempty binary word")
    p = args.bits if args.wrap else "0"
    v = Row(args.bits, -(n//2), p[::-1], p)
    engine, a, b = replay(v, n)
    print(engine)
    print("input", args.bits)
    print("one  ", a)
    print("two  ", b)
    print("cell   site   first   second")
    for s in range(n):
        print(f"{center(s):4} {-45*s-28:6} {60*s+50:7} {60*s+57:8}")
