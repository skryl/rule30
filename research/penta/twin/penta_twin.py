"""Replay Twin's one-bit controller with exactly two outputs at every cell.

Cycle simulation consults only the finite table. Runs of identical padding can
be counted instead of expanded. The independent verifier checks each decoded
instruction boundary against penta_counter.step.
"""
from functools import lru_cache
from itertools import groupby
from typing import NamedTuple

from research.penta.counter.penta_counter import SIGMA, TRANSFER, numeral, step


class Symbol(NamedTuple):
    tag: str
    pc: int | None       # None is the unique halted code.
    back: bool = False   # Stores the bit on an answer.
    cell: str = ""       # Empty for a blank, e.g. "YU" for a letter, "XE" for an edge.


class Entry(NamedTuple):
    ok: bool
    move: bool
    output: tuple[Symbol, Symbol]
    wrap: bool
    last: bool = False


ALARM = Symbol("answer", None, False)
CELLS = ("",) + tuple(r + c for r in "XY" for c in "ELRUV")
# A packet with a plus represents two letters. Its second letter is determined
# by the direction of the wing.
PACKETS = CELLS + ("XU+", "XV+", "YU+", "YV+")


def alphabet(n):
    """Exact page and code order from PentaTwinAlphabet.lean."""
    out = []
    for i in (None, *range(n)):
        for tag, values in (("stem", CELLS), ("seed", PACKETS)):
            out.extend(Symbol(tag, i, b, c) for b in (False, True) for c in values)
        out.extend((Symbol("rim", i), Symbol("rim", i, True), Symbol("latch", i),
                    Symbol("answer", i), Symbol("answer", i, True)))
    return tuple(out)


def label(p, i):
    return None if p[i][0] == "halt" else i


def dest(p, i, q):
    if i is None or p[i][0] == "halt":
        return None
    op = p[i]
    return label(p, op[2 if q and op[0] in ("decX", "decY") else 1])


def _effect(inst, q, back, c):
    """Return (ok, outgoing bit, unpadded list of cells)."""
    if not c:
        return True, q, ()
    r, d = c
    if inst == "inc" + r and d != "E":
        word = SIGMA[d][::-1] if back else SIGMA[d]
        return True, q, tuple(r + a for a in word)
    if inst != "dec" + r:
        return True, q, (c,)
    if d == "E":
        image = (c, r + "L") if back else (r + "L", c)
        return True, q, image if q else (c,)
    if d in "LR":
        opening = back if d == "L" else not back
        return q == opening, not opening, ()
    return True, q, (r + {"U": "LR", "V": "UV"}[d][q],)


def controller(p, q, a):
    return _entry(p, q, a)


@lru_cache(maxsize=65536)
def _entry(p, q, a):
    tag, i, b, c = a
    if tag == "stem":
        inst = "halt" if i is None else p[i][0]
        ok, move, img = _effect(inst, q, b, c)
        if len(img) == 3:
            img = (img[0], img[1] + "+")
        out = tuple(Symbol("seed", i, b, d) for d in img + ("",) * (2 - len(img)))
        return Entry(ok, move, out, not b)
    if tag == "rim":
        out = ((Symbol("latch", i), Symbol("seed", i, True)) if b else
               (Symbol("seed", i), Symbol("answer", i, q)))
        return Entry(True, q, out, not b)
    if tag == "answer":
        j = dest(p, i, b)
        return Entry(q == b, q, (Symbol("stem", j), Symbol("rim", j)), False, True)
    j = dest(p, i, q)
    if tag == "latch":
        return Entry(True, q, (Symbol("rim", j, True), Symbol("stem", j, True)), True)
    if tag != "seed":
        raise ValueError("Unknown Twin symbol")
    if c.endswith("+"):
        first, second = c[:2], c[0] + ("L" if b else "R")
    else:
        first, second = c, ""
    out = (Symbol("stem", j, b, first), Symbol("stem", j, b, second))
    return Entry(True, q, out, b)


def _halves(x, y):
    front = tuple("X" + a for a in numeral(x)) + ("XE",)
    front += tuple("Y" + a for a in numeral(y)) + ("YE",)
    return front, front[::-1]


def _append(runs, a, count):
    if count:
        if runs and runs[-1][0] == a:
            count += runs.pop()[1]
        runs.append((a, count))


def initial_runs(p, pc, x, y, h):
    """The exact padded input, represented as consecutive equal-symbol runs."""
    i = label(p, pc)
    front, rear = _halves(x, y)
    blanks = h - len(front) - 1
    if blanks < 0:
        raise ValueError("Both half words must fit in the initial capacity")
    out = [(Symbol("stem", i, False, c), 1) for c in front]
    _append(out, Symbol("stem", i), blanks)
    _append(out, Symbol("rim", i), 1)
    _append(out, Symbol("rim", i, True), 1)
    out.extend((Symbol("stem", i, True, c), 1) for c in rear)
    _append(out, Symbol("stem", i, True), blanks)
    return tuple(out)


def expand(runs):
    return tuple(a for a, n in runs for _ in range(n))


def encode(p, pc, x, y, h):
    return expand(initial_runs(p, pc, x, y, h))


def compress(w):
    return tuple((a, sum(1 for _ in group)) for a, group in groupby(w))


def _emit(runs, pair, n):
    a, b = pair
    if a == b:
        _append(runs, a, 2 * n)
    else:
        for _ in range(n):
            _append(runs, a, 1)
            _append(runs, b, 1)


def run_cycle(p, w):
    """One plain or broadcast Cycle, preserving runs of identical blanks."""
    start = False
    last = None
    if w and controller(p, False, w[-1][0]).last:
        e, multiplicity = w[-1]
        choices = [q for q in (False, True) if controller(p, q, e).ok]
        if multiplicity != 1 or len(choices) != 1:
            raise ValueError("Expected one final symbol with unique broadcast bit")
        start = choices[0]
        last = controller(p, start, e).output
        w = w[:-1]
    q = start
    pre, post = [], []
    pre_len, post_len = 0, int(last is not None)
    wrapped = True
    for a, n in w:
        e = controller(p, q, a)
        if n <= 0 or e.last or not e.ok or (e.wrap and not wrapped):
            raise ValueError("Invalid Twin scan")
        wrapped = e.wrap
        if wrapped:
            pre_len += n
        else:
            post_len += n
        dst = pre if wrapped else post
        if q == e.move:
            _emit(dst, e.output, n)
        else:
            # All nontrivial moves require one specific starting state.
            if n != 1:
                raise ValueError("Invalid repeated jump")
            _emit(dst, e.output, 1)
        q = e.move
    if pre_len != post_len or q != start:
        raise ValueError("Unbalanced scan")
    if last:
        _emit(post, last, 1)
    for a, n in pre:
        _append(post, a, n)
    return tuple(post)


def cycle(p, w):
    return expand(run_cycle(p, compress(w)))


def _check_boundary(p, state, h, w):
    pc, x, y = state
    if sum(n for _, n in w) != 2 * h:
        raise AssertionError("Wrong physical width")
    i = label(p, pc)
    if not all(a.pc == i for a, _ in w):
        raise AssertionError("Wrong label")
    core = tuple(a for a, n in w if a.tag != "stem" or a.cell for _ in range(n))
    if core != encode(p, pc, x, y, len(_halves(x, y)[0]) + 1):
        raise AssertionError("Wing content mismatch")
    if sum(n for a, n in w if controller(p, False, a).wrap) != h:
        raise AssertionError("Wrong rotation")


class Report(NamedTuple):
    n: int
    state: tuple[int, int, int]
    answer: Symbol
    alarm: bool
    length: int
    runs: int


def replay(p, pc, x, y, h, reports):
    """Check an arbitrary finite prefix, including repeated reports after halt."""
    state = pc, x, y
    u = initial_runs(p, pc, x, y, h)
    for n in range(reports):
        _check_boundary(p, state, h, u)
        v = run_cycle(p, u)
        if sum(count for _, count in v) != 4 * h:
            raise AssertionError("First cycle did not double")
        last, count = v[-1]
        if last.tag != "answer" or count != 1 or any(a.tag == "answer" for a, _ in v[:-1]):
            raise AssertionError("Missing or misplaced answer")
        if (last == ALARM) != (p[state[0]][0] == "halt"):
            raise AssertionError("Incorrect halt report")
        yield Report(n, state, last, last == ALARM, 4 * h, len(v))
        u = run_cycle(p, v)
        h *= 4
        state = step(p, *state)
    _check_boundary(p, state, h, u)


def date(frame, price, h, n):
    """Date in binary commands for F, A from a verified Tempo.Shape."""
    return 10 * frame * h + price * h * (2 * 4**n - 1) - 7


def warmup(frame, price, m):
    """Number of zero commands before the encoded Twin input of width 16**m."""
    if m < 0 or frame < 0 or price < max(20 * frame, 7):
        raise ValueError("Expected m, F nonnegative and A at least max(7, 20F)")
    return (price - 10 * frame) * (16**m - 1)


def tick(frame, price, j):
    """A common binary command date for every input size."""
    return date(frame, price, 1, j)


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description="Replay a two-counter transfer on Twin.")
    parser.add_argument("x", type=int, nargs="?", default=3)
    parser.add_argument("y", type=int, nargs="?", default=0)
    parser.add_argument("--capacity", type=int)
    parser.add_argument("--reports", type=int, default=12)
    args = parser.parse_args()
    capacity = (2**args.x + 2**args.y + 3 if args.capacity is None else args.capacity)
    print("   n   pc    X    Y   report   symbols   runs")
    for item in replay(TRANSFER, 0, args.x, args.y, capacity, args.reports):
        i, x, y = item.state
        print(f"{item.n:4} {i:4} {x:4} {y:4} {int(item.alarm):8} {item.length:9} {item.runs:6}")
