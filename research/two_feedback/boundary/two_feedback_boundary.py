"""Both counters unbounded, with direct X, Y and threshold observations."""
import argparse
from itertools import product
from typing import NamedTuple

from research.two_feedback.overview.two_feedback import MASK
from research.two_feedback.control.two_feedback_control import (
    LEVELS, MAPS, Program, Rule, OPCODES, seed, synthesize,
)
from research.two_feedback.overview.two_feedback_compile import fast
from research.two_feedback.parity.two_feedback_parity import DETECTOR
from research.general.recurrent.recurrent import _evolve


def packed(a, b, c):
    """First 1598 tape cells used by the Lean inverse-uniqueness proof."""
    raw = fast([OPCODES[i] for i in (a, b, c)], 0, 42)
    return int(raw[-1598:][::-1], 2)


def check_flags():
    """Replay the 27 certificate words forward into the expected commands."""
    for a, b, c in product(range(3), repeat=3):
        z = packed(a, b, c)
        assert z & 1 == (c != int(b != 0))
        assert (z >> 1597) == (a != 2)
        offset = 1598
        for q in (a, b):
            for t in range(42):
                offset -= 19
                assert ((z >> offset) & 0x7ffff) == OPCODES[q if not t else 0]
                z = _evolve(z, 13)
        assert z & 3 == OPCODES[c] >> 17


def _finals():
    """All exit predicates with X zero and Y at most three."""
    result = {}
    for w in product(range(3), repeat=6):
        a, b, c = w[:3]
        if a == 2 or c == int(b != 0):
            continue
        f = tuple(range(4))
        for i in w:
            f = tuple(MAPS[i][k] for k in f)
        if all(k % 2 == 0 for k in f):
            mask = sum((k == 0) << i for i, k in enumerate(f))
            result.setdefault(mask, w)
    return result


FINALS = _finals()


def schedule(rules, x, excess, q=0):
    """The unary excess is max(Y-3, 0). The live register is not an input."""
    if min(x, excess) < 0:
        raise ValueError("negative countdown or excess")
    words, boundaries = [], []
    for i in range(x+1):
        if not 0 <= q < len(rules):
            raise ValueError("invalid schedule label")
        rule = rules[q]
        boundaries.append(len(words))
        if i == x:
            if rule.accept not in range(16):
                raise ValueError("acceptance mask must have four bits")
            words.extend((2, 0, 1)*max(0, excess-x))
            words.extend(FINALS[rule.accept])
        else:
            if i < excess:
                words.extend((2, 0, 0))
            else:
                words.extend((0, 0, 0, 0)+synthesize(rule.transfer))
            q = rule.next
    return Program(tuple(words), tuple(boundaries))


def compile_board(rules, x, y, q=0):
    if y < 0:
        raise ValueError("negative Y")
    program = schedule(rules, x, max(y-3, 0), q)
    return seed(program.word, min(y, 3)), program.boundaries


class Sample(NamedTuple):
    tick: int
    center: int
    x_zero: int
    y_small: int
    level: int
    y_zero: int


class Trace(NamedTuple):
    samples: tuple[Sample, ...]
    hits: tuple[int, ...]


def replay(row, boundaries, edit=None):
    """Direct Rule 30. No predicted data values are used or restored."""
    k, rem = divmod(len(row.data)-102, 72)
    if rem or row.start != -66*k or row.left != "10" or row.right != "0":
        raise ValueError("invalid board geometry")
    if edit is not None and not 0 <= edit < len(boundaries):
        raise ValueError("edit must select a lap")
    if (not boundaries or boundaries[0] != 0 or any(a >= b for a, b in zip(boundaries, boundaries[1:]))
            or 42*(boundaries[-1]+6) > k):
        raise ValueError("invalid boundary samples")
    horizon = 13*k+27
    lo, hi = -64-horizon, 101+horizon
    z = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    samples, hits = [], []
    turns = {546*n: i for i, n in enumerate(boundaries)}
    for t in range(horizon+1):
        if t in turns:
            center = 6*k-252*boundaries[turns[t]]
            j = center-lo-t
            x_zero = (z >> (j-1598)) & 1
            small = (z >> (j-1)) & 1
            level = LEVELS.index((z >> j) & MASK)
        if t-1 in turns:
            j = center+72-lo-t
            samples.append(Sample(t-1, center, x_zero, small, level, (z >> j) & 1))
            if turns[t-1] == edit:
                z ^= 1 << j
        if (z >> (-64-lo-t)) & ((1 << 137)-1) == DETECTOR:
            hits.append(t)
        z ^= (z >> 1) | (z >> 2)
    return Trace(tuple(samples), tuple(hits))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("transfer", nargs="+", help="schedule, e.g. 1230 1232 3311")
    parser.add_argument("--accept", type=lambda s: int(s, 0), default=1)
    parser.add_argument("--edit", type=int, help="lap, from 0 through X")
    args = parser.parse_args()
    rules = tuple(Rule((i+1) % len(args.transfer), tuple(map(int, f)), args.accept)
                  for i, f in enumerate(args.transfer))
    row, boundaries = compile_board(rules, args.x, args.y)
    trace = replay(row, boundaries, args.edit)
    for s in trace.samples:
        print(s)
    print("hits", trace.hits)
