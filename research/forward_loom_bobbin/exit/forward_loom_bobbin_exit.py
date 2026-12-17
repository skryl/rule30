"""Compressed replay of the finite counter exit on the five-rule source.

Run the data frame literally. Each large suffix is specified by a
finite chain of inverse keys. Count its adjacent pairs to get the
exact size and command dates without materializing the installation.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from typing import NamedTuple

from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE
from research.forward_loom_bobbin.counter.forward_loom_bobbin_counter import HIGH, LOW, WIDTH, frame
from research.forward_loom_bobbin.cubic.forward_loom_bobbin_cubic import natural
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan, send
from research.forward_loom_bobbin.gear.forward_loom_bobbin_gear import PHASES

PATH = ((1, 1, 3, 4, 3), (2, 2, 1, 2, 0))
PACKETS = (
    (
        "000022200002202222003334111124311222200333431110414111433220220",
        "0000222000022333431101222122112000030222000222000200200002220220",
        "000022200002220222200313343122220211000022200003000200002220220",
        "00002220000233431411112431122220033343111043220000322220220",
        "0000222234334111124311222200022221111222212122220000322220220",
    ),
    (
        "0000222000022334314311222111122221100021222111120322220220",
        "00002220003334243111222211222202110000212222102200002220000322220220",
        "000022200002334312111243112220000211000022200003000200002220220",
        "00002220000223313431122211112212222111121221220000322220220",
        "00002220000233431411112431122211112222000232000200200002220220",
    ),
)


class Profile(NamedTuple):
    """All data needed to count the next key or packet bank."""
    first: int | None
    last: int | None
    edges: Counter

    @classmethod
    def of(cls, word):
        w = tuple(map(int, word))
        if not w:
            return cls(None, None, Counter())
        return cls(w[0], w[-1], Counter(zip(w, w[1:])))

    def counts(self):
        c = Counter()
        if self.first is not None:
            c[self.first] += 1
        for (_, b), k in self.edges.items():
            c[b] += k
        return c

    def span(self):
        """Length of the binary children of this residue word."""
        return sum(len(TABLE[r])*k for r, k in self.counts().items())

    def join(self, other):
        if self.first is None:
            return other
        if other.first is None:
            return self
        c = self.edges + other.edges
        c[self.last, other.first] += 1
        return Profile(self.first, other.last, c)

    def encode(self, bank):
        if self.first is None:
            return self
        c = Counter()
        for r, count in self.counts().items():
            for edge, k in bank[r].edges.items():
                c[edge] += k*count
        for (a, b), count in self.edges.items():
            c[bank[a].last, bank[b].first] += count
        return Profile(bank[self.first].first, bank[self.last].last, c)

    def key(self, p, q):
        """Exact.key p (q, self), including leading and trailing threes.

        Every output record ends in 2, leaving cursor r-1 for digit r.
        Each subsequent gap therefore depends only on its adjacent pair.
        """
        if self.first is None:
            return Profile.of("3"*((q-p) % 5))
        head = Profile.of("3"*((self.first-1-p) % 5)+"2")
        c = head.edges.copy()
        for (a, b), count in self.edges.items():
            for edge, k in Profile.of("2"+"3"*((b-a) % 5)+"2").edges.items():
                c[edge] += k*count
        end = Profile.of("3"*((q-self.last+1) % 5))
        return Profile(head.first, 2, c).join(end)


@cache
def packets():
    """Verify both cursor and output on all twenty path/packet cases."""
    for a, path in enumerate(PATH):
        for b, bank in enumerate(PACKETS):
            for r, word in enumerate(bank):
                digits = tuple(map(int, word))
                for p in path:
                    q, digits = send(p, digits)
                    if p != q:
                        raise AssertionError("packet changed an entering cursor")
                if digits != ((r,) if a == b else ()):
                    raise AssertionError("wrong decoder output")
    return tuple(tuple(map(Profile.of, bank)) for bank in PACKETS)


def child(p, word):
    return "".join(TABLE[(p+j) % 5] for j, c in enumerate(word) if c == "1")


def residual(a):
    """The stage-zero reading and the five sweeps through the decoder."""
    word = frame(f"{a}1")
    for p in PHASES:
        word = child(p, word)
    if word[LOW[0]] != "0" or int(word[HIGH[0]]) != a:
        raise AssertionError("wrong fourth reading")
    digits = scan(1, word).ones
    p = 4
    for cursor in PATH[a]:
        p, digits = send(p, digits)
        if p != cursor:
            raise AssertionError("wrong path")
    return digits


def cleanup(a, target):
    """Build a suffix backwards from the exact target FIFO.

    The first input cursor is fixed. On later sweeps try all five
    rotations and minimize the size one sweep ahead. The bound here
    is a replay guard for these two fixed frames only.
    """
    w = residual(a)
    p = PATH[a][-1]
    trace = []
    while w:
        if len(trace) >= 150:
            raise AssertionError("unexpected cleanup length")
        if trace:
            p = min(range(5), key=lambda z: len(send(0, send(z, w).ones).ones))
        q, w = send(p, w)
        trace.append((p, q))
    write, dest = scan(0, target)
    code = Profile.of(dest)
    for first, after in reversed(trace):
        code = code.key(after, write)
        write = first
    return code, len(trace)


class Row(NamedTuple):
    start: int
    pair: str
    high_command: int
    phase: int


class Trace(NamedTuple):
    cells: int
    rows: tuple[Row, ...]
    cleanup: int
    target: str


def replay(rounds, x, y, a):
    """Compute the dates of all generated readings in a common program."""
    natural(rounds)
    if not rounds or not isinstance(a, int) or a not in (0, 1):
        raise ValueError("expected positive rounds and one high input bit")
    left, lx = cleanup(0, x)
    right, ly = cleanup(1, y)
    west, east = packets()
    program = left.encode(west).join(right.encode(east))
    code = program.key(1, 4)
    lengths = [code.span()]
    p = 1
    for m in reversed(range(4*rounds)):
        q = PHASES[m % 4]
        code = code.key(q, p)
        lengths.append(code.span())
        p = q
    word = frame(f"{a}1")
    cells = len(word)+lengths.pop()
    t = cells
    word = child(0, word)
    rows = []
    for m in range(1, 4*rounds+1):
        i = m % 4
        p = t % 5
        if len(word) != WIDTH or p != (1 if m == 4*rounds else PHASES[i]):
            raise AssertionError("counter clock mismatch")
        pair = word[HIGH[i]]+word[LOW[i]]
        if int(pair, 2) != (2*a+m) % 4:
            raise AssertionError("counter did not increment")
        rows.append(Row(t, pair, t+HIGH[i], (t+HIGH[i]) % 5))
        t += len(word)+lengths.pop()
        word = child(p, word)
    if t % 5 != 4:
        raise AssertionError("wrong initial decoder phase")
    return Trace(cells, tuple(rows), (lx, ly)[a], (x, y)[a])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("rounds", type=int)
    parser.add_argument("zero", nargs="?", default="10000")
    parser.add_argument("one", nargs="?", default="")
    args = parser.parse_args()
    for bit in range(2):
        result = replay(args.rounds, args.zero, args.one, bit)
        print(f"Input {bit}1, {result.cells} initial cells")
        print(" ".join(r.pair for r in result.rows))
        print("Final high command", result.rows[-1].high_command)
        print("Decoder", PATH[bit], "cleanup sweeps", result.cleanup)
        print("Selected FIFO", scan(0, result.target))
