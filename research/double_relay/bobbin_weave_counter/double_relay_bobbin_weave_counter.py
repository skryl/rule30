"""Cell-by-cell replay of DoubleRelay.Bobbin.Weave.Counter.

A pass has exactly the Track.Controller operations. Only encode and read
use numeric counter values or absolute addresses. The first, middle and
active markers in the tape itself control the loop over address bits.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.two_ray.overview.two_ray import EXAMPLE, State, validate


PHASES = ("start", "check", "split", "feed", "finish")


class Cell(NamedTuple):
    pc: int
    phase: str
    x: bool
    y: bool
    first: bool
    middle: bool
    active: bool = True
    digit: bool = False
    test: tuple[bool, bool] = (True, False)


def code(c):
    """Zero-based Lean Counter.code with the identity PC encoding."""
    if c.pc < 0:
        raise ValueError("negative program counter")
    n = 5*c.pc + PHASES.index(c.phase)
    for b in (c.x, c.y, c.first, c.middle, c.active, c.digit, *c.test):
        n = 2*n + int(b)
    return n


def decode(i):
    """One cell of the complete alphabet, 1280 letters per instruction."""
    if i < 0:
        raise ValueError("negative letter")
    pc, phase = divmod(i >> 8, 5)
    flags = tuple(bool(i & (1 << j)) for j in reversed(range(8)))
    return Cell(pc, PHASES[phase], *flags[:6], flags[6:])


def _reverse(n, bits):
    return int(f"{n:0{bits}b}"[::-1], 2)


def encode(s, k=None):
    """Generate 2^(k+1) cells. The default is the smallest fitting level."""
    if min(s) < 0:
        raise ValueError("negative state component")
    if k is None:
        k = max(0, max(s.x, s.y).bit_length()-1)
    if k < 0 or max(s.x, s.y).bit_length() > k+1:
        raise ValueError("state does not fit level")
    x, y = _reverse(s.x, k+1), _reverse(s.y, k+1)
    return tuple(Cell(s.pc, "start", i == x, i == y, i == 0, i == 1 << k)
                 for i in range(1 << (k+1)))


def read(word):
    """Check and read a complete instruction boundary, including its geometry."""
    n = len(word)
    if n < 2 or n & (n-1):
        raise ValueError("width must be a power of two, at least two")
    bits = n.bit_length()-1
    x, = (i for i, c in enumerate(word) if c.x)
    y, = (i for i, c in enumerate(word) if c.y)
    s = State(word[0].pc, _reverse(x, bits), _reverse(y, bits))
    if tuple(word) != encode(s, bits-1):
        raise ValueError("not an instruction boundary")
    return s


def kind(table, c):
    if c.phase == "start":
        return "halt" if table[c.pc][0] == "halt" else "localStep"
    return "prefix" if c.phase == "split" else "broadcast"


def flag(table, c):
    if c.phase == "start":
        return False
    if c.phase == "split":
        return c.active
    if c.phase == "finish":
        return c.middle and c.digit
    selected = c.x if table[c.pc][0].endswith("X") else c.y
    return selected and (c.first if c.phase == "check" else c.digit)


def _feed(test, a, b):
    eq, inc = test
    return eq and a == b, (eq and not a and b) or (inc and a and not b)


def output(table, b, c):
    """One finite table entry, matching the argument order of Counter.output."""
    op, *args = table[c.pc]
    if c.phase == "start":
        if op == "halt":
            return ()
        return c._replace(phase="check"), Cell(c.pc, "check", False, False, False, False)
    down = op.startswith("dec")
    if c.phase == "check":
        if down and b:
            return (c._replace(phase="start", pc=args[1]),)
        return (c._replace(phase="split"),)
    if c.phase == "split":
        return (c._replace(phase="feed", active=c.active and b, digit=not b),)
    if c.phase == "feed":
        a, d = (c.digit, b) if down else (b, c.digit)
        return (c._replace(phase="finish", test=_feed(c.test, a, d)),)
    if c.phase != "finish":
        raise ValueError("unknown phase")
    if not b:
        return (c._replace(phase="split", digit=False),)
    pc = args[0] if args else c.pc
    x, y = (c.test[1], c.y) if op.endswith("X") else (c.x, c.test[1])
    return (Cell(pc, "start", x, y, c.first, c.middle),)


def step(table, word):
    """One Track.step, checking Track.Ready on every nonempty input."""
    if not word:
        return ()
    mode = kind(table, word[0])
    if any(kind(table, c) != mode for c in word):
        raise ValueError("mixed pass kinds")
    if mode == "halt":
        return ()
    b = False
    if mode == "broadcast":
        count = sum(flag(table, c) for c in word)
        if count > 1:
            raise ValueError("multiple broadcast flags")
        b = bool(count)
    out = []
    for c in word:
        if mode == "prefix":
            b ^= flag(table, c)
        out.extend(output(table, b, c))
    if mode == "prefix" and b:
        raise ValueError("odd prefix flag count")
    return tuple(out)


def instruction(table, word):
    """Run until the next start phase or empty tape. Return pass count and tape."""
    validate(table, read(word))
    ticks = 0
    while True:
        ticks += 1
        word = step(table, word)
        if not word or word[0].phase == "start":
            return ticks, word


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--x", type=int, default=2)
    parser.add_argument("--y", type=int, default=0)
    parser.add_argument("--steps", type=int, default=8)
    args = parser.parse_args()
    cells = encode(State(0, args.x, args.y))
    passes = 0
    print(passes, len(cells), read(cells))
    for _ in range(args.steps):
        taken, cells = instruction(EXAMPLE, cells)
        passes += taken
        print(passes, len(cells), read(cells) if cells else "empty")
        if not cells:
            break
