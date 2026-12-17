"""Three-state monitor obstructions at fixed sites on original Queue inputs.

Compute the exact finite trace with a clipped right-frame preparation and
an ordinary light-cone replay. Check all transition tables independently of
the transposed Lean certificate.
"""

import argparse
from itertools import product

from research.compass_queue.overview.compass_queue import header, launch
from research.compass.tally.compass_tally import Board, evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, binary


PILOT = Program(("10", "01", ""))
REPEAT_ONE = Program(("1",))


def period_bound(x, ticks):
    """An observed high return extends over d low cells after d doublings."""
    if min(x, ticks) < 0:
        raise ValueError("expected a nonnegative packed row and age")
    y, t = x, 0
    bound = 1 << x.bit_length()
    while ticks % bound > 2*max(1, t) and t < ticks:
        step = max(1, t)
        y = evolve(y, step)
        t += step
        bound = min(bound, t << (x ^ y).bit_length())
    return bound


def trace(program, tape, site, length, backend="auto", *, direct=False):
    """Read successive bits at the same absolute site from tick zero."""
    if length < 1:
        raise ValueError("empty observation")
    board = Board(0, header(program))
    age = board.P * launch(0, tape) + 1
    shift = max(0, length-1-site)
    packed = int(board.header[::-1], 2) << shift
    if not direct:
        age %= period_bound(packed, age)
    suffix = evolve(packed, age)
    # No requested light cone reaches a cell below this exact suffix.
    row = Row(f"{suffix:b}"[::-1], -shift)
    name, bits = sample(row, [(t, site, 1) for t in range(length)], backend)
    return name, "".join(bits)


def live(table):
    """States with a path to an emitting edge, represented by destination 3."""
    targets = {3}
    for _ in range(3):
        targets |= {q for q in range(3) if table[2*q] in targets
                    or table[2*q+1] in targets}
    return targets - {3}


def survivors(bits):
    """Number of viable tables after each prefix, allowing any start."""
    word = [int(b) for b in binary(bits)]
    counts = [0] * (len(word)+1)
    for table in product(range(4), repeat=6):
        active = live(table)
        states = active
        if states:
            counts[0] += 1
        for t, b in enumerate(word, 1):
            states = {table[2*q+b] for q in states} & active
            if not states:
                break
            counts[t] += 1
    return counts


def examples():
    for site, length in ((0, 31), (13, 28), (14, 28), (20, 34)):
        yield PILOT, "0", "001", site, length
    yield REPEAT_ONE, "0001", "00", 0, 26


def check(program, quiet, accepted, site, length, backend="auto", *, direct=False):
    name, bits = trace(program, quiet, site, length, backend, direct=direct)
    _, other = trace(program, accepted, site, length, backend, direct=direct)
    if bits != other:
        raise AssertionError("the traces differ")
    counts = survivors(bits)
    if counts[-1]:
        raise AssertionError("some transition table survives")
    return name, bits, counts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--direct", action="store_true",
                        help="skip phase reduction, including 220 million tick preparations")
    args = parser.parse_args()
    for program, quiet, accepted, site, length in examples():
        name, bits, counts = check(program, quiet, accepted, site, length, args.backend,
                                   direct=args.direct)
        print(name, program.rules, site, bits, "first zero at", counts.index(0))
