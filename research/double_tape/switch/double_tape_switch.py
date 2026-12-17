#!/usr/bin/env python3
"""A rolling countdown whose stored parity bit receives another counter's zero."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_tape.overview import double_tape as tape
from research.general.orbits.orbits import cone
from research.general.packets.relay import evolve, packed


@dataclass(frozen=True)
class Switch:
    tick: int
    b: int
    c: int
    parity: int
    zero: int
    write: int
    reference: tuple[int, ...]
    actual: tuple[int, ...]


def rolling(a, b, c, width, *, spacing=None, saved=0):
    """Observe the two counts on one trajectory through B's first zero.

    The second simulation is an independent reference for all taps at
    the phase of the final write. It never supplies cells to the first.
    """
    if width < 1:
        raise ValueError("a rolling binary count needs at least one bit")
    size = 1 << width
    w = a+9*size+9 if spacing is None else spacing
    row = tape.triple(a, b, c, width, spacing=w, saved=saved)
    reference = tape.stream(w, spacing=w)
    bank = tape.taps(w, width, spacing=w)
    lo = min(bank.rays)
    o = tape.dock(w)
    pos = tuple(j-lo for j in bank.rays)
    assert pos[0] == o-lo-5
    stop = o+4040*b+3744
    x = packed(cone(row, lo, stop))
    m = size-c
    z = evolve(packed(cone(reference, lo, stop+4040*m)), 2020*m)

    def word(y):
        return tuple((y >> j) & 1 for j in pos)

    observations = []
    for i in range(b+1):
        bits = word(x)
        assert bits == word(z)
        current = (-bank.decode(bits)) % size
        incoming = tape._count(tape._first(x, o-lo+1684), 1818)
        assert bits[0] == current % 2
        x = evolve(x, 1871)
        zero = (x >> (o-lo-1)) & 1
        assert zero == int(incoming == 0)
        x = evolve(x, 2)
        z = evolve(z, 1873)
        actual, ideal = word(x), word(z)
        assert actual[0] == bits[0] ^ zero
        assert ideal[0] == bits[0] and actual[1:] == ideal[1:]
        observations.append(Switch(2020*i, incoming, current, bits[0], zero,
                                   actual[0], ideal, actual))
        if zero:
            return observations
        x = evolve(x, 2020-1873)
        z = evolve(z, 2020-1873)
    raise AssertionError("no zero observed within the allocated cone")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int)
    parser.add_argument("b", type=int)
    parser.add_argument("c", type=int)
    parser.add_argument("width", type=int)
    args = parser.parse_args()
    for event in rolling(args.a, args.b, args.c, args.width):
        print(event)
