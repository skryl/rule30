"""An eight-tick Rule 30 circuit for one complete two-counter instruction.

Each 17-cell region computes one bit. All outputs, including the next
label and next-instruction halt bit, occupy the same positions in every
mode. Iteration reinstalls a new circuit after reading the last row.
"""
import argparse
from typing import NamedTuple

from research.two_ray.overview.two_ray import EXAMPLE, State, validate
from research.two_six.overview.two_six import initial
from research.two_six.tile.two_six_tile import Patch


# (constant template, physical sites of the four input bits)
PARTS = (
    (124546, (12, 6, 3, 8)),
    (124551, (12, 4, 6, 8)),
    (104992, (10, 3, 14, 8)),
    (124452, (12, 11, 8, 6)),
)


def part(k, *inputs):
    base, sites = PARTS[k]
    return base + sum((x & 1) << i for x, i in zip(inputs, sites, strict=True))


def sense(op, d):
    if op == "decX":
        return d & 1, 0
    if op == "decY":
        return d % 3 & 1, d % 3 >> 1
    return int(op == "halt"), 0


def digit(op, d, a, b, c):
    """Make three cones. Each variable input depends on just one source digit."""
    x, y = sense(op, d)
    if op in ("decX", "incY"):
        # The upper two bits of u encode its quotient by two.
        u, v = (b, c) if op == "decX" else (a, b)
        return tuple(part(k, x, v, u >> 1, u >> (0 if k == 0 else 2)) for k in range(3))
    if op == "halt":
        return tuple(part(3, x, y, b >> k, b >> k) for k in range(3))
    u, v = (b, c) if op == "decY" else (a, b)
    return (part(3, x, y, u//3, b),
            part(3, x, y, v % 3, b >> 1),
            part(3, x, y, v % 3 >> 1, b >> 2))


def words(table, record):
    pc, digits = record
    validate(table, State(pc, 0, 0))
    if any(not 0 <= b < 6 for b in digits):
        raise ValueError("invalid digit")
    op, *args = table[pc]
    yes = args[0] if args else pc
    no = args[-1] if args else pc
    d = digits[0] if digits else 0
    x, y = sense(op, d)
    yield part(3, x, y, table[yes][0] == "halt", table[no][0] == "halt")
    for q in range(len(table)):
        yield part(3, x, y, q == yes, q == no)
    data = (0, *digits, 0, 0)
    for i in range(len(digits)+1):
        yield from digit(op, d, *data[i:i+3])


def install(table, record):
    blocks = tuple(words(table, record))
    return Patch(0, 17*len(blocks), sum(w << (17*i) for i, w in enumerate(blocks)))


class Result(NamedTuple):
    halt: bool
    pc: int
    digits: tuple


def decode(last, labels, n):
    """Uniform readout from the tick-eight row and the two frame dimensions."""
    slots = [last.at(8+17*i) for i in range(1+labels+3*(n+1))]
    active = slots[1:labels+1]
    if sum(active) != 1:
        raise ValueError("invalid one-hot label")
    data = slots[labels+1:]
    digits = tuple(a+2*b+4*c for a, b, c in zip(data[::3], data[1::3], data[2::3], strict=True))
    if any(d >= 6 for d in digits):
        raise ValueError("invalid output digit")
    return Result(bool(slots[0]), active.index(1), digits)


def cycle(table, record, force=None):
    """When force is supplied, replace every tick-one flag before resuming."""
    seed = install(table, record)
    first = seed.tick()
    if force is not None:
        if force not in (0, 1) or not table[record[0]][0].startswith("dec"):
            raise ValueError("a test instruction and a Boolean answer are required")
        mask = sum(1 << (i-first.start) for i in range(11, seed.stop, 17))
        first = first._replace(bits=first.bits | mask if force else first.bits & ~mask)
    return decode(first.run(7), len(table), len(record[1]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int, nargs="?", default=2)
    parser.add_argument("y", type=int, nargs="?", default=1)
    parser.add_argument("--steps", type=int, default=12)
    args = parser.parse_args()
    record = initial(EXAMPLE, State(0, args.x, args.y))
    for i in range(args.steps):
        seed = install(EXAMPLE, record)
        result = cycle(EXAMPLE, record)
        print(f"{i:3}  sites {seed.stop:5}   {EXAMPLE[record[0]][0]:4}  "
              f"flag {seed.tick().at(11)}   next {result.pc}   halt {int(result.halt)}   "
              f"digits {''.join(map(str, result.digits))}")
        if result.halt:
            break
        record = result.pc, result.digits


if __name__ == "__main__":
    main()
