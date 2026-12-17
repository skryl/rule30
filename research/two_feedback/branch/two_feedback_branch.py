"""A live PC bit and two unbounded counters on one scheduled Rule 30 tape."""
import argparse
from itertools import product
from typing import NamedTuple

from research.general.recurrent.recurrent import _evolve
from research.general.recurrent_program.recurrent_program import _ground
from research.two_feedback.overview.two_feedback import MASK
from research.two_feedback.boundary.two_feedback_boundary import schedule
from research.two_feedback.control.two_feedback_control import LEVELS, MAPS, OPCODES, Rule, seed
from research.two_feedback.parity.two_feedback_parity import DETECTOR
from research.two_feedback.full.two_feedback_search import path


# Indexed by the value forced onto the PC as seen by the next transfer.
WIRES = ((2, 70), (1, 56))


def certificates():
    """Packed proof paths for all 24 interventions."""
    for q, level, bit in product(range(3), range(4), range(2)):
        t, site = WIRES[bit]
        z = _evolve(OPCODES[q] | (LEVELS[level] << 19), t)
        j = site+19-t
        assert ((z >> j) & 1) == (level % 2 == 0)
        start, size, first = path(z ^ (1 << j), 121-2*t, 13-t)
        middle = (start[-1] << 779) | int(_ground(779), 2)
        end, kept, last = path(middle, size[-1]+779, 533)
        out = MAPS[q][level % 2 + 2*bit]
        assert kept[-1] >= 102 and end[-1] & MASK == LEVELS[out]
        yield q, level, bit, first, last


def compile_board(rules, x, y, pc, q=0):
    if y < 0 or pc not in (0, 1):
        raise ValueError("expected nonnegative Y and a PC bit")
    program = schedule(rules, x, max(y-1, 0), q)
    return seed(program.word, int(y > 0)+2*pc), program.boundaries


class Sample(NamedTuple):
    tick: int
    center: int
    x_zero: int
    y_small: int
    pc: int
    first_zero: int
    second_zero: int


class Trace(NamedTuple):
    samples: tuple[Sample, ...]
    hits: tuple[int, ...]


def replay(row, boundaries, edits=None):
    """Apply an optional {lap: forced PC} script in an uninterrupted cone.

    The tap values in each sample are taken before the requested edit
    at that tick. Each edit writes exactly one cell by complementing it.
    """
    k, rem = divmod(len(row.data)-102, 72)
    if rem or row.start != -66*k or row.left != "10" or row.right != "0":
        raise ValueError("invalid board geometry")
    if (not boundaries or boundaries[0] != 0 or any(a >= b for a, b in zip(boundaries, boundaries[1:]))
            or 42*(boundaries[-1]+6) > k):
        raise ValueError("invalid boundary samples")
    if edits is None:
        edits = {}
    if any(not 0 <= i < len(boundaries) or b not in (0, 1) for i, b in edits.items()):
        raise ValueError("each edit needs a valid lap and PC bit")
    horizon = 13*k+27
    lo, hi = -64-horizon, 101+horizon
    z = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    samples, hits = [], []
    turns = {546*n: i for i, n in enumerate(boundaries)}
    for t in range(horizon+1):
        if t in turns:
            i = turns[t]
            center = 6*k-252*boundaries[i]
            j = center-lo-t
            x_zero = (z >> (j-1598)) & 1
            y_small = (z >> (j-1)) & 1
            pc = (z >> (j+77)) & 1
            level = LEVELS.index((z >> j) & MASK)
            assert pc == level//2
        if t-1 in turns:
            j = center+56-lo-t
            first = (z >> j) & 1
            if edits.get(i) == 1:
                z ^= 1 << j
        if t-2 in turns:
            j = center+70-lo-t
            samples.append(Sample(t-2, center, x_zero, y_small, pc, first, (z >> j) & 1))
            if edits.get(i) == 0:
                z ^= 1 << j
        if (z >> (-64-lo-t)) & ((1 << 137)-1) == DETECTOR:
            hits.append(t)
        z ^= (z >> 1) | (z >> 2)
    return Trace(tuple(samples), tuple(hits))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("pc", type=int, choices=(0, 1))
    parser.add_argument("transfer", nargs="+", help="schedule, e.g. 3012 1232 3311")
    parser.add_argument("--accept", type=lambda s: int(s, 0), default=12)
    parser.add_argument("--force", nargs=2, type=int, metavar=("LAP", "PC"), action="append")
    args = parser.parse_args()
    rules = tuple(Rule((i+1) % len(args.transfer), tuple(map(int, f)), args.accept)
                  for i, f in enumerate(args.transfer))
    row, times = compile_board(rules, args.x, args.y, args.pc)
    trace = replay(row, times, dict(args.force or ()))
    for s in trace.samples:
        print(s)
    print("hits", trace.hits)
