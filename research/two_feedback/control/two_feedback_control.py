"""Compile a two-counter schedule and replay its literal Rule 30 board."""
import argparse
from functools import lru_cache
from itertools import product
from typing import NamedTuple

from research.general.recurrent.recurrent import _evolve
from research.general.recurrent_program.recurrent_program import _ground
from research.general.rule30.rule30 import Row
from research.two_feedback.overview.two_feedback import MASK
from research.two_feedback.overview.two_feedback_compile import compact, fast
from research.two_feedback.parity.two_feedback_parity import DETECTOR
from research.two_feedback.full.two_feedback_search import path


LEVELS = (0x1d2013ccb0966e3ac7d746dae6, 0x6efe29f97e5c39587d746dae6,
          0x2356a4a6b0966e3ac7d746dae6, 0x33118f3e97e5c39587d746dae6)
OPCODES = (280326, 468189, 52207)
MAPS = ((1, 2, 3, 0), (1, 2, 3, 2), (3, 3, 1, 1))


def certificates():
    """Recover the 24 certified stride paths from the central packets."""
    for q, level, edit in product(range(3), range(4), range(2)):
        z = _evolve(OPCODES[q] | (LEVELS[level] << 19), 1)
        assert ((z >> 90) & 1) == (level == 0)
        start, size, first = path(z ^ (edit << 90), 119, 12)
        middle = (start[-1] << 779) | int(_ground(779), 2)
        end, kept, plan = path(middle, size[-1]+779, 533)
        out = MAPS[q][level ^ (2*edit)]
        assert kept[-1] >= 102 and end[-1] & MASK == LEVELS[out]
        yield q, level, edit, first, plan


def library():
    """All nonempty programs through length 7, with uniform six-slot predicates."""
    layer = {tuple(range(4)): ()}
    result = {}
    for n in range(1, 8):
        layer = {tuple(g[i] for i in f): w+(q,)
                 for f, w in layer.items() for q, g in enumerate(MAPS)}
        for f, w in layer.items():
            if f not in result or (n == 6 and f[0] % 2 == f[1] % 2):
                result[f] = w
    return result


PROGRAMS = library()


def synthesize(f):
    """Return a word implementing the four outputs f[0] through f[3]."""
    try:
        return PROGRAMS[tuple(f)]
    except KeyError as exc:
        raise ValueError("unavailable transfer for these three opcodes") from exc


def predicate(mask, low=0):
    """Output high bit (mask >> input) & 1 and prescribed low bit."""
    if low not in (0, 1) or not 0 <= mask < 16:
        raise ValueError("need a four-bit mask and one low bit")
    return synthesize(low+2*((mask >> i) & 1) for i in range(4))


class Rule(NamedTuple):
    next: int
    transfer: tuple[int, ...]
    accept: int


class Program(NamedTuple):
    word: tuple[int, ...]
    boundaries: tuple[int, ...]


def schedule(rules, x, q=0):
    """Compile the X passes and exit predicate without knowing Y."""
    if x < 0:
        raise ValueError("negative countdown")
    words, boundaries = [], []
    for i in range(x+1):
        if not 0 <= q < len(rules):
            raise ValueError("invalid schedule label")
        rule = rules[q]
        boundaries.append(len(words))
        if i == x:
            # The detector accepts a low and high bit of zero.
            words.extend(predicate(rule.accept ^ 15))
        else:
            words.extend(synthesize(rule.transfer))
            q = rule.next
    return Program(tuple(words), tuple(boundaries))


@lru_cache(maxsize=16)
def _tape(word):
    if any(q not in range(3) for q in word):
        raise ValueError("invalid command")
    qs = tuple(OPCODES[q] for q in word)
    n = len(qs)
    tape = compact(qs, 15+56*n, 42)
    return tape if tape is not None else fast(qs, 15+85720*n, 42)


def seed(word, level):
    if level not in range(4):
        raise ValueError("Y must be a two-bit register")
    tape = _tape(tuple(word))
    return Row(tape + f"{LEVELS[level]:0102b}"[::-1], -66*(len(tape)//72), "10")


class Trace(NamedTuple):
    register: tuple[int, ...]
    commands: tuple[int, ...]
    flags: tuple[int, ...]
    hits: tuple[int, ...]


def replay(row, slots, edit=None):
    """Read commands and packets directly. Optionally invert one zero cell."""
    k, rem = divmod(len(row.data)-102, 72)
    if rem or slots < 0 or k < 42*slots or row.start != -66*k or row.left != "10" or row.right != "0":
        raise ValueError("invalid board geometry")
    if edit is not None and not 0 <= edit < slots:
        raise ValueError("edit must select a slot")
    horizon = 13*k+27
    lo, hi = -64-horizon, 101+horizon
    z = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    levels, commands, flags, hits = [], [], [], []
    for t in range(horizon+1):
        n, dt = divmod(t, 546)
        j = 6*k-252*n-lo-t
        if n <= slots and dt == 0:
            level = LEVELS.index((z >> j) & MASK)
            assert level == ((z >> (j+40)) & 1) + 2*((z >> (j+77)) & 1)
            levels.append(level)
            if n < slots:
                commands.append((z >> (j-15)) & 3)
        if n < slots and dt == 1:
            flags.append((z >> (j+72)) & 1)
            if n == edit:
                z ^= 1 << (j+72)
        if (z >> (-64-lo-t)) & ((1 << 137)-1) == DETECTOR:
            hits.append(t)
        z ^= (z >> 1) | (z >> 2)
    return Trace(tuple(levels), tuple(commands), tuple(flags), tuple(hits))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int, choices=range(4))
    parser.add_argument("transfer", nargs="+", help="cyclic schedule, e.g. 1230 1232 3311")
    parser.add_argument("--accept", type=lambda s: int(s, 0), default=1, help="mask of accepting Y values")
    parser.add_argument("--edit", type=int, help="lap to intervene on, from 0 through X")
    args = parser.parse_args()
    rules = tuple(Rule((i+1) % len(args.transfer), tuple(map(int, f)), args.accept)
                  for i, f in enumerate(args.transfer))
    program = schedule(rules, args.x)
    if args.edit is not None and not 0 <= args.edit <= args.x:
        parser.error("edit lap outside program")
    edit = None if args.edit is None else program.boundaries[args.edit]
    row = seed(program.word, args.y)
    result = replay(row, len(program.word), edit)
    print("commands", result.commands)
    print("levels", tuple(result.register[i] for i in program.boundaries))
    print("zeroes", tuple(result.flags[i] for i in program.boundaries))
    print("hits", result.hits)
