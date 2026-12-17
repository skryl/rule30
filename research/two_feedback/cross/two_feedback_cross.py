"""Two-counter transfers in which each live bit can set the other."""
import argparse

from research.general.recurrent_program.recurrent_program import CLOCK, _ground
from research.general.rule30.rule30 import Row
from research.two_feedback.overview.two_feedback import MASK
from research.two_feedback.boundary.two_feedback_boundary import FINALS
from research.two_feedback.branch.two_feedback_branch import replay
from research.two_feedback.overview.two_feedback_compile import compact, fast
from research.two_feedback.control.two_feedback_control import LEVELS, MAPS, OPCODES, Program, Rule
from research.two_feedback.full.two_feedback_search import path


DENSE = (
    418906, 460777, 382420, 336799, 393984, 437049, 355042, 457618,
    437353, 453917, 441772, 514399, 21798, 386480, 229304, 362401,
    323129, 225290, 336049, 36183, 134151, 406567, 312332, 354867,
    319246, 432202, 189268, 103604, 313845, 482289, 376376, 351680,
    383036, 322366, 464491, 288165, 482967, 329085, 280571, 26497,
    416745, 387947,
)
ACTIONS = MAPS + ((1, 3, 0, 2),)
TURNS = tuple((q,) + (CLOCK,)*41 for q in OPCODES) + (DENSE + (CLOCK,)*42,)


def certificates():
    """Recover each packet's widths and strides for the 42 commands and clock lock."""
    for level, z in enumerate(LEVELS):
        n, plan = 102, []
        for q in DENSE:
            rows, widths, steps = path((z << 19) | q, n+19, 13)
            z, n = rows[-1], widths[-1]
            plan.append((n, steps))
        k = 19*42
        rows, widths, last = path((z << k) | int(_ground(k), 2), n+k, 13*42)
        assert widths[-1] >= 102 and rows[-1] & MASK == LEVELS[ACTIONS[3][level]]
        yield level, tuple(plan), last


def cost(word):
    """Time in 546-tick units."""
    return sum(2 if j == 3 else 1 for j in word)


def library():
    """Reproduce the full Lean table by exact-cost dynamic programming."""
    layers = [{tuple(range(4)): ()}]
    for n in range(1, 13):
        layer = {}
        for j, action in enumerate(ACTIONS):
            k = n - (2 if j == 3 else 1)
            if k >= 0:
                for f, word in layers[k].items():
                    layer.setdefault(tuple(action[i] for i in f), word+(j,))
        layers.append(layer)
    return layers[12]


PROGRAMS = library()


def synthesize(f):
    """Four outputs in order Y+2*PC, always at exactly 12 time units."""
    try:
        return PROGRAMS[tuple(f)]
    except KeyError as exc:
        raise ValueError("expected four output levels between 0 and 3") from exc


def packed():
    """Packed table in the order used by Cross.programs."""
    from itertools import product
    for f in product(range(4), repeat=4):
        word = PROGRAMS[f]
        yield len(word) + sum(j << (4+2*i) for i, j in enumerate(word))


def schedule(rules, x, excess, q=0):
    """No input PC or low Y bit enters the compiler. Boundaries are costs."""
    if min(x, excess) < 0:
        raise ValueError("negative countdown or excess")
    words, boundaries = [], []
    elapsed = 0
    for i in range(x+1):
        if not 0 <= q < len(rules):
            raise ValueError("invalid schedule label")
        rule = rules[q]
        boundaries.append(elapsed)
        if i == x:
            if rule.accept not in range(16):
                raise ValueError("acceptance mask must have four bits")
            words.extend((2, 0, 1)*max(0, excess-x))
            words.extend(FINALS[rule.accept])
        else:
            code = (2, 0, 0) if i < excess else (0, 0, 0, 0)+synthesize(rule.transfer)
            words.extend(code)
            elapsed += cost(code)
            q = rule.next
    return Program(tuple(words), tuple(boundaries))


def seed(word, level):
    if level not in range(4) or any(i not in range(4) for i in word):
        raise ValueError("invalid initial packet or command")
    turns = tuple(q for i in word for q in TURNS[i])
    n = cost(word)
    tape = compact(turns, 15+56*n, 1)
    if tape is None:
        tape = fast(turns, 15+85720*n, 1)
    return Row(tape + f"{LEVELS[level]:0102b}"[::-1], -66*(len(tape)//72), "10")


def compile_board(rules, x, y, pc, q=0):
    if y < 0 or pc not in (0, 1):
        raise ValueError("expected nonnegative Y and a PC bit")
    program = schedule(rules, x, max(y-1, 0), q)
    return seed(program.word, int(y > 0)+2*pc), program.boundaries


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("pc", type=int, choices=(0, 1))
    parser.add_argument("transfer", nargs="+", help="schedule, e.g. 1302 2103")
    parser.add_argument("--accept", type=lambda s: int(s, 0), default=8)
    parser.add_argument("--force", nargs=2, type=int, metavar=("LAP", "PC"), action="append")
    args = parser.parse_args()
    rules = tuple(Rule((i+1) % len(args.transfer), tuple(map(int, f)), args.accept)
                  for i, f in enumerate(args.transfer))
    row, times = compile_board(rules, args.x, args.y, args.pc)
    trace = replay(row, times, dict(args.force or ()))
    for sample in trace.samples:
        print(sample)
    print("hits", trace.hits)
