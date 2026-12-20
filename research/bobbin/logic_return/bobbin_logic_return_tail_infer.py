"""Verify the pop pairs and infer free passive routes for the terminal word."""

from argparse import ArgumentParser
from itertools import product
from pathlib import Path
from typing import NamedTuple

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive

FAMILY = Path(__file__).with_name('tail_family.txt')


class Pair(NamedTuple):
    key: str
    after: tuple[str, str]
    digits: tuple[int, int]
    before: tuple[str, str]
    unit: str
    suffix: str

    def exits(self):
        return tuple(w[1:]+w[0] for w in self.before)

    def job(self):
        return ' '.join((self.key, *self.exits(), *map(str, self.digits)))


def symbols(s):
    if set(s)-set('01234'):
        raise ValueError('high residues must lie between 0 and 4')
    return tuple(map(int, s))


def verify(pair):
    """Check the divider, each head removal and the final conversion from 2."""
    def sends(s, u, t, v):
        if drive(symbols(s), symbols(u)) != (symbols(t), symbols(v)):
            raise ValueError(f'invalid pop pair {pair.key}')

    if (len(set(map(len, pair.before))) != 1 or pair.before[0][0] != pair.before[1][0] or
            not 1 <= pair.digits[0] < pair.digits[1] <= 4):
        raise ValueError(f'bad cursor, lengths or digits in {pair.key}')
    for a, x, d in zip(pair.before, pair.after, pair.digits):
        if not a.endswith(pair.suffix):
            raise ValueError(f'missing unit conversion in {pair.key}')
        sends(a, pair.unit*d, x, '')
        sends(x, pair.unit*5, x, pair.unit)
    sends(pair.suffix, '2', pair.suffix, pair.unit)


def pairs(path=FAMILY):
    for line in path.read_text().splitlines():
        k, x, y, i, j, a, b, u, f = line.split()
        yield Pair(k, (x, y), (int(i), int(j)), (a, b), u, f)


def undo(exit_path, row):
    """Read exit phases from the top down to recover the entering path."""
    phases = []
    for q in exit_path:
        p = (q-row.count(3)) % 5
        phases.append(p)
        row = send(p, row).ones
    return tuple(phases), row


def route(exit_path, high, offset, seed):
    """Infer one path in Tail.Infer.accepts with a free share of the digit."""
    p = (exit_path[0]-offset) % 5
    w = tuple((p+x) % 5 for x in seed)
    t, row = undo(exit_path[1:], w)
    q, v = send(p, row)
    k = len(v)-len(w)
    if q != exit_path[0] or not 0 <= k <= high or v != ((p+1) % 5,)*k+w:
        return None
    path = (p,)+t
    if drive(path, (2,)) != (path, (2,)*5):
        return None
    return ''.join(map(str, path)), k


def solutions(pair, limit):
    """Small exact reference for checking the native scanner."""
    e, f = map(symbols, pair.exits())
    x, y = pair.digits
    for n in range(limit+1):
        for seed in product(range(5), repeat=n):
            for r in range(5):
                a = route(e, x, r, seed)
                if a is None:
                    continue
                b = route(f, y, r, seed)
                if b is not None:
                    yield r, ''.join(map(str, seed)), a, b


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('--jobs', action='store_true', help='supply input to tail_infer.cpp')
    p.add_argument('--pair', help='test one fixture by its numeric index')
    args = p.parse_args()
    selected = [row for row in pairs() if args.pair is None or args.pair == row.key]
    if not selected:
        p.error('unknown pair')
    for pair in selected:
        verify(pair)
        if args.jobs:
            print(pair.job())
    if not args.jobs:
        print('Verified', len(selected), 'pairs of pop histories')


if __name__ == '__main__':
    main()
