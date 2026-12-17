"""Two nonlinear operations on one target and a growing contact sequence.

A finite simulation uses packed bits in right-moving coordinates.
Selecting different x, h and d changes only three initial cells.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.mini.mini import advance, hstep, prepare, program, witness

X_RAY, H_RAY, TARGET = -16, -25696, -25736


def put(row, bit, value):
    if value not in (0, 1):
        raise ValueError("expected a bit")
    return row ^ ((((row >> bit) & 1) ^ value) << bit)


def loaded(x, h, d):
    """Return enough of the actual row for the entire target test."""
    row, origin = prepare((), 644, 1)
    row = advance(row, 9)
    row = put(row, origin+X_RAY, x)
    row = put(row, origin+H_RAY, 1-h)
    row = put(row, origin+TARGET, d)
    return row, origin


class Sample(NamedTuple):
    tick: int
    ray: int
    site: int
    bit: int
    label: str


def experiment(x, h, d, replace=None, controls=None):
    """Optionally replace the first write, the two late controls, or both."""
    row, origin = loaded(x, h, d)
    now = 0

    def read(tick, ray, value, label):
        nonlocal row, now
        assert tick >= now
        row = advance(row, tick-now)
        now = tick
        bit = (row >> (origin+ray)) & 1
        assert bit == value, (tick, ray, bit, value, label)
        return Sample(tick, ray, ray+tick, bit, label)

    yield read(0, X_RAY, x, "input x")
    yield read(0, H_RAY, 1-h, "complement of h")
    yield read(0, TARGET, d, "stored d")
    yield read(1, X_RAY, 1-x, "first link")
    yield read(19, -42, 1-x, "next operand")
    yield read(23, TARGET, d, "old target")
    yield read(24, TARGET, 1-d, "complement of d")
    yield read(25, TARGET, d ^ h, "first target write")
    f = d ^ h
    if replace is not None:
        row = put(row, origin+TARGET, replace)
        f = replace
        yield read(25, TARGET, f, "replacement")
    yield read(17949, -25656, x, "link 642")
    yield read(17967, -25682, x, "received x")
    yield read(17968, TARGET, f, "first target returns")
    yield read(17969, TARGET, 1-f, "complement of first write")
    yield read(17969, TARGET+51, x, "late x")
    yield read(17969, TARGET+15, h, "late h")
    if controls is None:
        yield read(17976, H_RAY, h, "old control site")
        yield read(17977, H_RAY, x ^ h, "XOR")
        yield read(17995, TARGET+14, 1-(x & h), "NAND")
        yield read(18004, TARGET, 1-(f ^ h), "before second write")
    else:
        x, h = controls
        row = put(row, origin+TARGET+51, x)
        row = put(row, origin+TARGET+15, h)
        yield read(17969, TARGET+51, x, "substituted x")
        yield read(17969, TARGET+15, h, "substituted h")
    yield read(18005, TARGET, f ^ ((1-x) & h), "second target write")


def contacts(records=(), initial=1, extra=0, count=20):
    """Keep and restore one first departure. Follow the later contacts."""
    if extra < 0 or count < 1:
        raise ValueError("expected nonnegative extra stages and a positive count")
    a = 94*len(records)+extra
    row, origin = prepare(records, a+643+count)
    if initial != 1:
        row = put(row, origin-2, initial)
    _, tile = witness()
    j = -25696-40*a
    p = origin+j
    tick = 28*a+9
    for t in range(tick+1):
        bit = (row >> p) & 1
        stock = (tile >> ((j+48705+9045*t) % 11510)) & 1
        assert (bit != stock) == (t == tick)
        if t < tick:
            row = hstep(row)
    assert bit == 0 and stock == 1
    other = row ^ (1 << p)
    for k in range(count):
        r = p-40*k
        ordinary = (row >> r) & 1
        changed = (other >> r) & 1
        assert (ordinary, changed) == (0, 1)
        yield tick+28*k, j+tick-12*k, ordinary, changed
        row, other = advance(row, 28), advance(other, 28)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="011")
    parser.add_argument("--replace", type=int, choices=(0, 1))
    parser.add_argument("--controls", type=int, nargs=2, choices=(0, 1))
    parser.add_argument("--contacts", type=int)
    parser.add_argument("--program", default="")
    args = parser.parse_args()
    if args.contacts is not None:
        w = program(args.program) if args.program else ()
        print(" tick   site    ordinary    changed")
        for event in contacts(w, count=args.contacts):
            print("{:5} {:7} {:10} {:10}".format(*event))
    else:
        if len(args.bits) != 3 or any(b not in "01" for b in args.bits):
            parser.error("supply three bits xhd")
        print(" tick    ray    site   bit   observation")
        for event in experiment(*map(int, args.bits), replace=args.replace,
                                controls=args.controls):
            print("{:5} {:7} {:7} {:5}   {}".format(*event))
