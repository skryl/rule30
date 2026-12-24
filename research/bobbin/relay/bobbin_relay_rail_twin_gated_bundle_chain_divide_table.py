"""Select a pair of unary commands with a computed residue.

One command adds to the quotient and the other writes the rear.
The program depends on the table and bounds alone. Every observation
comes from one autonomous forward Rule 30 row.
"""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_divide import (
    extend, front_at, pin,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_choice import launch
from research.general.orbits.orbits import sample


def commands(gains, outputs):
    """The first bank jumps to one private block, all others pass silently."""
    if len(gains) != len(outputs) or not gains or min(min(gains), min(outputs)) < 0:
        raise ValueError("expected two nonempty natural tables of equal width")
    lengths = [g+1 for g in gains]
    total = sum(lengths)
    offset = 0
    dispatch, body = [], []
    for z in reversed(range(len(gains))):
        dispatch.append(offset+z)
        offset += lengths[z]
        body.extend([0]*gains[z])
        body.append(outputs[z]+total-offset)
    return dispatch + body


def install(row, bias, program):
    for d in program:
        row = extend(row, d+1)
        bias += 1171+87*d
    return row, bias


def run(row, bias, bound, gains, outputs, ceiling):
    """Encode one division and the branch bank, then expose the output pins."""
    program = commands(gains, outputs)
    if ceiling < max(outputs) or min(bound, bias) < 0:
        raise ValueError("invalid bound, bias or ceiling")
    row, bias = install(row, bias, [len(gains)-1]*bound + program)
    row, _ = install(row, 0, [ceiling]*ceiling)
    return row, bias+2


@lru_cache(maxsize=2)
def compact(a):
    if a not in (1, 2):
        raise ValueError("expected one or two")
    return run(launch(0, 2-a, 1, 0, 31), 787, 2, (0, 2), (1, 0), 1)


class Result(NamedTuple):
    front: int
    rear_bits: tuple[int, ...]


def observe(row, bias, ceiling, front_bound, *, backend="auto"):
    if min(ceiling, front_bound) < 0:
        raise ValueError("invalid readout bounds")
    rear = [pin(ceiling+1, ceiling-r) for r in range(ceiling+1)]
    front = [front_at(bias, ceiling+1, 0, r) for r in range(front_bound+1)]
    requests = sorted(rear+front)
    engine, data = sample(row, [(t, site, 1) for t, site in requests], backend)
    cells = dict(zip(requests, data))
    value = next((r for r, p in enumerate(front) if cells[p] == "0"), None)
    if value is None:
        raise ValueError("front marker not reached")
    return engine, Result(value, tuple(int(cells[p]) for p in rear))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=int, choices=(1, 2))
    args = parser.parse_args()
    row, bias = compact(args.input)
    print(observe(row, bias, 1, 3))


if __name__ == "__main__":
    main()
