"""Replay the finite Penta controller from Rule30.Penta.Counter.

Here a word is a tuple of symbolic letters. This level has neither a raw binary
clock nor any Rule 30 readout. cycle() executes just the letter table and the
two scan rules. A separate Two interpreter checks whole configurations.
"""

from functools import lru_cache
from typing import NamedTuple


class Symbol(NamedTuple):
    tag: str      # current, pending, answer
    pc: int
    reg: bool     # False for X, True for Y. On an answer, the zero flag.
    cell: str     # left, mid, right, L,R,U,V (front), l,r,u,v (back), or ""


class Entry(NamedTuple):
    ok: bool
    move: bool
    output: tuple[Symbol, ...]
    wrap: bool
    last: bool


MARKERS = ("left", "mid", "right")
CELLS = MARKERS + tuple("LRUVlruv")
SIGMA = {"L": "U", "R": "LUR", "U": "V", "V": "LVR"}
# Instructions use the Lean argument order decX(nonzero, zero).
TRANSFER = (("decX", 1, 2), ("incY", 0), ("halt",))


def alphabet(n):
    """All symbols in the same order as Counter.alphabet n."""
    page = tuple((tag, r, c) for tag in ("current", "pending")
                 for r in (False, True) for c in CELLS)
    page += (("answer", False, ""), ("answer", True, ""))
    return tuple(Symbol(tag, i, reg, c) for i in range(n) for tag, reg, c in page)


def numeral(n):
    if n < 0:
        raise ValueError("Counters must be nonnegative")
    letters = "L"
    for _ in range(n):
        letters = "".join(SIGMA[d] for d in letters)
    return letters


def _block(tag, i, r, value):
    front = numeral(value)
    cells = (*front, *MARKERS, *front[::-1].lower())
    return tuple(Symbol(tag, i, r, c) for c in cells)


def encode(pc, x, y):
    """Counter.input on a Two.Config."""
    return _block("current", pc, False, x) + _block("current", pc, True, y)


def stage(pc, reg, selected, other):
    """Independent predicted intermediate word after a test."""
    front = numeral(max(0, selected - 1))
    back = front[::-1].lower()
    return (tuple(Symbol("pending", pc, reg, c) for c in back)
            + _block("pending", pc, not reg, other)
            + tuple(Symbol("pending", pc, reg, c) for c in front)
            + (Symbol("answer", pc, selected == 0, ""),))


def controller(p, q, a):
    """All five Controller fields, including outputs for disallowed inputs."""
    return _rule(tuple(p[a.pc]), q, a)


@lru_cache(maxsize=65536)
def _rule(op, q, a):
    tag, i, r, c = a
    inst = op[0]
    target = inst == "decY"

    def dest(z):
        return op[2 if z else 1] if inst in ("decX", "decY") else i

    if tag == "answer":
        # The tag stores zero in the reg field.
        out = tuple(Symbol("current", dest(r), target, m) for m in MARKERS)
        return Entry(q == r, r, out, False, True)

    back = c in ("l", "r", "u", "v")
    if tag == "pending":
        wrap = back if r == target else not target
        return Entry(True, q, (Symbol("current", dest(q), r, c),), wrap, False)

    if tag != "current":
        raise ValueError("Unknown counter symbol")
    if inst == "halt":
        return Entry(True, q, (), False, False)
    if inst in ("incX", "incY"):
        image = (c,)
        if r == (inst == "incY") and c not in MARKERS:
            image = SIGMA[c.upper()]
            if back:
                image = image[::-1].lower()
        out = tuple(Symbol("current", op[1], r, d) for d in image)
        return Entry(True, q, out, False, False)
    if inst not in ("decX", "decY"):
        raise ValueError("Unknown instruction")
    if r != target:
        return Entry(True, q, (Symbol("pending", i, r, c),), target, False)
    if c == "mid":
        return Entry(True, q, (Symbol("answer", i, q, ""),), True, False)
    if c in ("left", "right"):
        d = "L" if c == "left" else "l"
        out = (Symbol("pending", i, r, d),) if q else ()
        return Entry(True, q, out, c == "left", False)
    if c.upper() in ("L", "R"):
        before = back if c.upper() == "L" else not back
        return Entry(q == before, not before, (), not back, False)
    d = {"U": "LR", "V": "UV"}[c.upper()][q]
    out = (Symbol("pending", i, r, d.lower() if back else d),)
    return Entry(True, q, out, not back, False)


def cycle(p, w):
    """One Cycle. No inspection of a Two.Config or decoded counter value."""
    stop = len(w)
    start = False
    last = ()
    if w and controller(p, False, w[-1]).last:
        stop -= 1
        choices = [q for q in (False, True) if controller(p, q, w[-1]).ok]
        if len(choices) != 1:
            raise ValueError("Expected a unique allowed broadcast state")
        start = choices[0]
        last = controller(p, start, w[-1]).output
    q = start
    pre, post = [], []
    wrapped = True
    for j in range(stop):
        e = controller(p, q, w[j])
        if e.last or not e.ok or (e.wrap and not wrapped):
            raise ValueError(f"Illegal scan at position {j}")
        wrapped = e.wrap
        (pre if wrapped else post).extend(e.output)
        q = e.move
    if q != start:
        raise ValueError("The scan state did not return")
    post.extend(last)
    post.extend(pre)
    return tuple(post)


def step(p, pc, x, y):
    """Separate interpreter for Rule30.Two.step."""
    op = p[pc]
    match op:
        case ("incX", j):
            return j, x + 1, y
        case ("incY", j):
            return j, x, y + 1
        case ("decX", k, j):
            return (j, 0, y) if x == 0 else (k, x - 1, y)
        case ("decY", k, j):
            return (j, x, 0) if y == 0 else (k, x, y - 1)
        case ("halt",):
            return pc, x, y
        case _:
            raise ValueError("Unknown instruction")


def replay(p, pc, x, y, instructions):
    """Yield (cycles, source configuration, symbolic word) at each boundary.

    The final erasure is counted as a cycle. A caller chooses the number of
    instructions to replay, including the halt if desired.
    """
    t = 0
    w = encode(pc, x, y)
    yield t, (pc, x, y), w
    for _ in range(instructions):
        inst = p[pc][0]
        w = cycle(p, w)
        t += 1
        if inst in ("decX", "decY"):
            r = inst == "decY"
            if w != stage(pc, r, y if r else x, x if r else y):
                raise AssertionError("Test stage mismatch")
            w = cycle(p, w)
            t += 1
        pc, x, y = step(p, pc, x, y)
        expected = () if inst == "halt" else encode(pc, x, y)
        if w != expected:
            raise AssertionError("Boundary mismatch")
        yield t, (pc, x, y), w
        if not w:
            return


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description="Move X into Y, then halt.")
    parser.add_argument("x", type=int, nargs="?", default=4)
    parser.add_argument("y", type=int, nargs="?", default=1)
    args = parser.parse_args()
    print("cycles   pc   X   Y   symbols")
    for t, (pc, x, y), word in replay(TRANSFER, 0, args.x, args.y, 2 * args.x + 2):
        print(f"{t:6} {pc:4} {x:3} {y:3} {len(word):9}")
