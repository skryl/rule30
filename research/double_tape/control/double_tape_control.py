#!/usr/bin/env python3
"""Replay the restoring upper region with an independently loaded target."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_tape.overview.double_tape import _natural
from research.double_tape.branch.double_tape_branch import STEP, fields, machine
from research.double_tape.cycles.double_tape_cycles import Strip
from research.general.packets.relay import evolve


@dataclass(frozen=True)
class Command:
    tick: int
    before: int
    after: int
    zero: int
    old_target: int
    new_target: int


def driver(v, target, epochs, *, switch=None):
    """The only optional intervention flips the high bit of B at one epoch."""
    _natural(v, target, epochs)
    if max(v, target) > 1:
        raise ValueError("expected two bits")
    if switch is not None:
        _natural(switch)
        if switch >= epochs:
            raise ValueError("switch out of range")
    strip = Strip(machine(1+2*v, target=0), 177, 200, 0)
    x = (strip.start & ~1) | target
    results = []
    for n in range(epochs):
        if n == switch:
            x ^= 1 << (184-177)
        a, before, _, _, _ = fields(x >> 5)
        z = strip.advance(x, 8)
        aa, after, _, _, _ = fields(z >> 5)
        pulse = evolve(z | strip.upper, 24)
        zero = (pulse >> (182-177)) & 1
        y = strip.advance(z, 8*63)
        assert (a, aa, before, after) in ((3, 0, 1, 0), (3, 0, 3, 2))
        assert zero == (after == 0)
        assert x ^ y == 1-zero
        results.append(Command(64*STEP*n, before, after, zero, x & 1, y & 1))
        x = y
    return results


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("v", type=int, choices=(0, 1))
    parser.add_argument("target", type=int, choices=(0, 1))
    parser.add_argument("--epochs", type=int, default=2)
    parser.add_argument("--switch", type=int)
    args = parser.parse_args()
    for row in driver(args.v, args.target, args.epochs, switch=args.switch):
        print(row)
