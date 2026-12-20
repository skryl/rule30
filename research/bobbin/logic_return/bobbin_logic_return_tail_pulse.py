"""Why a shared phase history cannot divide 030403 and multiply 2."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_ages import UNIT
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send


def row(p, w):
    cursor, result = send(p, tuple(map(int, w)))
    if cursor != p:
        raise ValueError('unexpected cursor change')
    return ''.join(map(str, result))


def counts(w):
    if '3' in w:
        raise ValueError('count recurrence requires no threes')
    return tuple(w.count(c) % 5 for c in '0124')


def advance(a):
    z, o, t, f = a
    return t, (o+f) % 5, f, z


def shift(a, p):
    z, o, t, f = a
    return (f, (o+f) % 5, t, z, 0)[p]


class Result(NamedTuple):
    explored: int
    contacts: tuple[str, ...]
    history: str
    divider: str
    multiplier: str
    period: int


def check():
    waiting = [('', UNIT*5, '2')]
    contacts, leaves = [], []
    for s, x, y in waiting:
        if y == '22222':
            raise AssertionError('multiplier finished early')
        if x.count('3') % 5 or y.count('3') % 5:
            continue
        if x.startswith(y) or x.endswith(y):
            contacts.append(s)
            continue
        if len(s) == 5:
            leaves.append((s, x, y))
            continue
        for p in range(5):
            waiting.append((s+str(p), row(p, x), row(p, y)))
    (path, x, y), = leaves
    start = a, b = counts(x), counts(y)
    seen = set()
    while (a, b) not in seen:
        seen.add((a, b))
        if [p for p in range(5) if shift(a, p) == shift(b, p) == 0] != [4]:
            raise AssertionError('the cursor is not forced')
        if not any(b) or not any(advance(b)):
            raise AssertionError('the five equal residues have not been excluded')
        a, b = advance(a), advance(b)
    if (a, b) != start:
        raise AssertionError('unexpected transient')
    return Result(len(waiting), tuple(contacts), path, x, y, len(seen))


def main():
    p = ArgumentParser(description=__doc__)
    p.parse_args()
    print(check())


if __name__ == '__main__':
    main()
