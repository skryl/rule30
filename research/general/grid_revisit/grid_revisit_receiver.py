"""A runtime signal selects an operation on three raw register cells."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.follow import hidden_tile_follow_station as station


@dataclass(frozen=True)
class Record:
    first: int
    second: int
    target: int


def install(a, b, c, h, m, u):
    """The target and two selectors are independent of the eastern program."""
    if any(bit not in (0, 1) for bit in (h, m, u)):
        raise ValueError("receiver cells must be binary")
    row = station.install(a, b, c)
    return Row(f"{int(h)}{int(m)}{int(u)}10" + row.data, -549)


def replay(a, b, c, h, m, u, *, flip=False, backend="auto"):
    row = install(a, b, c, h, m, u)
    windows = [(155, 0, 1), (375, 0, 1), (507, -42, 1)]
    engine, bits = sample(row, windows, backend, flip=(155, 0) if flip else None)
    observed = Record(*map(int, bits))
    first = a | b
    second = (first ^ int(flip)) & c
    expected = Record(first, second, h ^ (1-u if m else second))
    if observed != expected:
        raise AssertionError((expected, observed))
    return engine, observed


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for name in "abchmu":
        parser.add_argument(name, type=int, choices=(0, 1))
    parser.add_argument("--flip", action="store_true", help="invert site 0 after sampling tick 155")
    args = parser.parse_args()
    engine, result = replay(args.a, args.b, args.c, args.h, args.m, args.u, flip=args.flip)
    print(engine, "diagnostic" if args.flip else "ordinary orbit")
    print(f"site 0 at ticks 155 and 375 reads {result.first} then {result.second}")
    print(f"site -42 at tick 507 reads {result.target}")
