"""Diagnostic edits to the live operands of the stationary Lace alarm."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.collision.overview.collision import PULSE
from research.collision.cutoff.collision_cutoff import board, due, origin
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary
from research.general.weighted.weighted import TRIT


@dataclass(frozen=True)
class Report:
    engine: str
    pins: tuple
    edits: tuple
    hits: tuple


def replay(u, v, supplied=None, backend="auto"):
    """The ordinary board depends only on u, v. Sampling precedes each edit."""
    row = board(u, v, backend)
    n = len(u)
    if supplied is None:
        supplied = u
    supplied = binary(supplied)
    if len(supplied) != n:
        raise ValueError("expected one replacement bit per pair")
    t, j = 0, origin(n, 0)
    edits, pins = [], []
    end = due(2340*n)
    tests = {(end+1, 0): "1010101010101"}
    for a, b, p in zip(u, v, supplied, strict=True):
        tests[t, j] = TRIT.states[1]
        contact = (t+432, j-212)
        pins.append(contact)
        tests[contact] = a
        if a != p:
            edits.append(contact)
        delta = 12*int(p != b)
        tests[t+852+delta, j-452+delta] = TRIT.states[2 if delta else 0]
        t += 2340+5*delta
        j += 5*delta-1246
    tests[t, j] = TRIT.states[1]
    points = [(s, 12, 16) for s in range(end+180)]
    points.extend((s, i, len(bits)) for (s, i), bits in tests.items())
    points.sort()
    engine, seen = sample(row, points, backend, flips=edits)
    hits = []
    for (s, i, w), bits in zip(points, seen, strict=True):
        if (s, i) in tests and tests[s, i] != bits:
            raise AssertionError((s, i, bits, tests[s, i]))
        if i == 12 and w == 16 and bits == PULSE:
            hits.append(s)
        if i == 12 and s > end and bits[0] != "1":
            raise AssertionError("unexpected low after cutoff")
    if hits != ([end] if supplied == v else []):
        raise AssertionError(("response", hits))
    return Report(engine, tuple(pins), tuple(edits), tuple(hits))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("u")
    cli.add_argument("v")
    cli.add_argument("--supply", help="diagnostic replacement for the live first operand")
    args = cli.parse_args()
    print(replay(args.u, args.v, args.supply))
