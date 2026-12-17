"""Exact Track replay with binary strings stored as concatenation DAGs.

Only binary lengths and the fixed common substitution word determine
the next selection. The optional decoder reads the resulting packed
word independently and checks the shadow and guard invariants.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache
from typing import NamedTuple

from research.double_relay_bobbin_track.symbolic.double_relay_bobbin_track_layout import Layout, counter, index, mark, rows


@dataclass(frozen=True, slots=True, eq=False)
class Word:
    """A leaf is either bits zeros or blocks copies of P."""
    bits: int
    blocks: int = 0
    children: tuple = ()


class Result(NamedTuple):
    word: Word
    sweeps: int
    commands: int


class Builder:
    """Intern nodes within one pass. No past states are retained."""
    def __init__(self, size):
        self.size = size
        self.leaves = {}
        self.groups = {}

    def run(self, n):
        if n not in self.leaves:
            self.leaves[n] = Word(n*self.size, n) if n > 0 else Word(-n)
        return self.leaves[n]

    def join(self, words):
        children = tuple(w for w in words if w.bits)
        if len(children) == 1:
            return children[0]
        if children not in self.groups:
            bits = sum(w.bits for w in children)
            blocks = sum(w.blocks for w in children)
            if not blocks:
                return self.run(-bits)
            self.groups[children] = Word(bits, blocks, children)
        return self.groups[children]


def initial(layout, letters):
    """Raw frames for the initial symbols in Track.initial."""
    if not letters or any(not 0 <= x < len(layout.table) for x in letters):
        raise ValueError("expected a nonempty word in the alphabet")
    b = Builder(layout.N)
    return b.join(b.join(b.run(r) for r in (-s, 1, s-layout.width[s]))
                  for s in mark(letters))


def advance(layout, root):
    """Run through the odd-index substitution, measuring literal CTS dates.

    Each selector starts at phase zero. One sweep at p=0 costs 20*n
    cyclic commands. The sweep at p=1 includes 8*(N-1) extra commands
    per incoming high bit, including branches which will be discarded.
    """
    n = root.bits
    if not n or not root.blocks:
        raise ValueError("use drain on a zero word")
    m = 4*(n & -n)
    if n % m != m//4:
        raise ValueError("incorrect selector alignment")
    builder = Builder(layout.N)

    @cache
    def visit(u, z):
        if not u.blocks:
            return builder.run(-((u.bits+m-1-z)//m)), 0
        if not u.children:
            runs = layout.pick(m, z)
            count = u.blocks*layout.prior_ones(m//2, z % (m//2))
            if len(runs) == 1:
                return builder.run(runs[0]*u.blocks), count
            if u.blocks != 1:
                raise ValueError("a repeated payload is not pure padding")
            return builder.join(builder.run(r) for r in runs), count
        pieces = []
        total = 0
        for child in u.children:
            v, count = visit(child, z)
            pieces.append(v)
            total += count
            z = (z-child.bits) % m
        return builder.join(pieces), total

    out, ones = visit(root, m//2)
    visit.cache_clear()
    sweeps = m.bit_length()-1
    commands = 0
    for _ in range(sweeps):
        commands += 20*n
        n = (n+1)//2
    return Result(out, sweeps, commands+8*(layout.N-1)*ones)


def drain(root):
    """Finish a finite all-zero word through the first empty tape."""
    if root.blocks:
        raise ValueError("expected pure zero padding")
    n = root.bits
    phase = sweeps = cost = 0
    while n:
        sweeps += 1
        cost += 20*n
        phase, n = (phase+n) % 2, (n+1-phase)//2
    return Result(Word(0), sweeps, cost)


def reduce(layout, root, empty, one, join):
    """Check Packed in reverse. Each width is a multiple of B/2, so the
    preceding zero count modulo B/2 locates a symbol without expanding P.
    Summarize emitted letters by one(x) and concatenate summaries using
    join(iterable) with identity empty. The same subgraph may occur many times.
    """
    half = layout.B//2

    @cache
    def visit(u, position, following, lead):
        if not u.blocks:
            return position-u.bits, following, lead, empty
        if u.children:
            pieces = []
            for v in reversed(u.children):
                position, following, lead, letters = visit(v, position, following, lead)
                pieces.append(letters)
            return position, following, lead, join(reversed(pieces))
        s = position % half
        if s not in layout.symbols or position != s-layout.width[s]:
            raise ValueError("incorrect frame width")
        position = s
        if not s:
            return position, following, lead, empty
        if u.blocks != 1:
            raise ValueError("unknown symbol")
        if s == 2 and following == -2:
            return position, -1, lead, empty
        if s == 1 and following == -1:
            return position, following, lead, empty
        if s >= 3:
            x = s//3-1
            if s % 3 == 0 and x == following:
                return position, following, lead, empty
            if s % 3 and following != -2 and not lead:
                return position, x, s % 3 == 2, one(x)
        raise ValueError("invalid shadow, guard or lead")

    position, _, lead, letters = visit(root, 0, -2, False)
    visit.cache_clear()
    if position or not lead:
        raise ValueError("misaligned word or missing lead")
    return letters


def read(layout, root):
    """Return every decoded letter of a packed binary tape."""
    return reduce(layout, root, (), lambda x: (x,), lambda chunks: tuple(
        x for chunk in chunks for x in chunk))


def source_bit(layout, root, i):
    """Random access to the raw Weave.input of any resulting binary word."""
    if not 0 <= i < 8*root.bits:
        raise IndexError(i)
    j, b = divmod(i, 8)
    while root.children:
        for child in root.children:
            if j < child.bits:
                root = child
                break
            j -= child.bits
    return int(b == (layout.bit(j % layout.N) if root.blocks else 0))


def chunks(root, pattern):
    """Yield all literal output in order for modest size cross-checks."""
    if root.children:
        for v in root.children:
            yield from chunks(v, pattern)
    elif root.blocks:
        for _ in range(root.blocks):
            yield pattern
    else:
        for i in range(0, root.bits, 65536):
            yield "0"*min(65536, root.bits-i)


def replay(table, state, limit, full=False):
    """Replay binary Track selections and independently verify controller states."""
    layout = Layout(rows(table, full))
    code = counter.code if full else index
    cells = counter.encode(state)
    tape = initial(layout, tuple(map(code, cells)))
    sweeps = commands = 0
    yield 0, Result(tape, 0, 0), cells
    for tick in range(1, limit+1):
        tape, ds, dc = advance(layout, tape)
        sweeps += ds
        commands += dc
        cells = counter.step(table, cells)
        if tape.blocks:
            if read(layout, tape) != tuple(map(code, cells)):
                raise AssertionError("controller mismatch")
        elif cells:
            raise AssertionError("early halt")
        else:
            tape, ds, dc = drain(tape)
            sweeps += ds
            commands += dc
        yield tick, Result(tape, sweeps, commands), cells
        if not cells:
            return


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--x", type=int, default=2)
    parser.add_argument("--y", type=int, default=0)
    parser.add_argument("--passes", type=int, default=91)
    parser.add_argument("--full", action="store_true", help="use the 1280-letter alphabet per label")
    args = parser.parse_args()
    start = counter.State(0, args.x, args.y)
    for t, result, cells in replay(counter.EXAMPLE, start, args.passes, args.full):
        if not cells or cells[0].phase == "start":
            print(t, counter.read(cells) if cells else "empty",
                  "sweeps", result.sweeps, "CTS commands", result.commands)
