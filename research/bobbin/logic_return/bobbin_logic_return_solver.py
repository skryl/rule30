"""Solve a Bobbin word equation on every phase history at a chosen depth.

In '40X2X', X marks two occurrences of the same unknown word. All
other characters name literal residues of highs in the five-rule FIFO.
The output is a shared concatenation of ordinary finite words.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.forward_loom_bobbin.exact.forward_loom_bobbin_exact import Pool
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send

try:
    import numpy as np
except ImportError:
    np = None


def template(text):
    if set(text) - set('01234X'):
        raise ValueError('only residues 0 through 4 and X allowed')
    return text.split('X')


class Tables:
    """Direct permutations of all base-five histories, first phase first."""

    def __init__(self, depth, vector=True):
        if depth < 0:
            raise ValueError('expected a nonnegative depth')
        self.vector = vector and np is not None
        self.identity = self.indices(1)
        self.letters = [self.identity] * 5
        for _ in range(depth):
            width = len(self.identity)
            letters = []
            for r in range(5):
                rows = []
                for p in range(5):
                    q, child = send(p, (r,))
                    t = self.word(child)
                    if self.vector:
                        rows.append(q*width+t)
                    else:
                        rows.extend(q*width+i for i in t)
                letters.append(np.concatenate(rows) if self.vector else tuple(rows))
            self.letters = letters
            self.identity = self.indices(5*width)

    def indices(self, n):
        return np.arange(n, dtype=np.intp) if self.vector else tuple(range(n))

    def inverse(self, a):
        if self.vector:
            b = np.empty_like(a)
            b[a] = self.identity
            return b
        b = [0] * len(a)
        for i, x in enumerate(a):
            b[x] = i
        return tuple(b)

    def same(self, a, b):
        return np.array_equal(a, b) if self.vector else a == b

    def join(self, a, b):
        return b[a] if self.vector else tuple(b[i] for i in a)

    def copies(self, a, n):
        if n < 0:
            raise ValueError('expected a nonnegative count')
        b = self.identity
        while n:
            if n & 1:
                b = self.join(b, a)
            n //= 2
            if n:
                a = self.join(a, a)
        return b

    def word(self, digits):
        a = self.identity
        for r in digits:
            a = self.join(a, self.letters[int(r)])
        return a

    def fill(self, chunks, x):
        a = chunks[0]
        for b in chunks[1:]:
            a = self.join(self.join(a, x), b)
        return a


class Solution(NamedTuple):
    pool: Pool
    word: int
    updates: int
    action: tuple[int, ...]


def solve(left, right, depth, vector=True):
    """Stop at the first exact equality. The Lean bound is (5**depth-1)//4."""
    p, q = template(left), template(right)
    d = (len(p)-len(q)) % 5
    if d == 0:
        raise ValueError('the numbers of holes must differ modulo five')
    gain = d**3
    tables = Tables(depth, vector)
    pool = Pool()

    def prepare(chunks):
        return [tables.word(c) for c in chunks], [pool.leaf(c) for c in chunks]

    def fill(nodes, x):
        return pool.join(nodes[0], *(pool.pair(x, w) for w in nodes[1:]))

    p, lp = prepare(p)
    q, lq = prepare(q)
    x, word = tables.identity, 0
    order = len(x)
    for j in range((order-1)//4+1):
        a = tables.fill(p, x)
        b = tables.fill(q, x)
        if tables.same(a, b):
            return Solution(pool, word, j, tuple(map(int, x)))
        error = tables.join(tables.inverse(a), b)
        x = tables.join(x, tables.copies(error, gain))
        tape = pool.pair(pool.copies(fill(lp, word), order-1), fill(lq, word))
        word = pool.pair(word, pool.copies(tape, gain))
    raise AssertionError('exceeded the proved correction bound')


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('left', nargs='?', default='40X2X')
    ap.add_argument('right', nargs='?', default='X310')
    ap.add_argument('--depth', type=int, default=4)
    args = ap.parse_args()
    ans = solve(args.left, args.right, args.depth)
    print(f'{args.left} = {args.right} on all {len(ans.action)} phase histories')
    length = ans.pool.length[ans.word]
    highs = str(length) if length.bit_length() < 512 else f'<2^{length.bit_length()}'
    print(f'{ans.updates} corrections, {highs} highs, {len(ans.pool.nodes)} shared nodes')
    if length <= 100:
        w = ''.join(str(ans.pool.digit(ans.word, i)) for i in range(length))
        print(f'X = {w!r}')


if __name__ == '__main__':
    main()
