"""Compile an arbitrary function of N modulo 25 into the five-appendant FIFO.

The input is N repetitions of 32 followed by the same program for every N.
The raw binary queue contains the answer three cells from the end after
four whole sweeps. The replay only executes ordinary cyclic-tag updates.
"""
from argparse import ArgumentParser
from functools import lru_cache

from .bobbin_logic_return import SLOTS, sweep as binary_sweep
from .bobbin_logic_return_fold import spell, sweep

BASIS = '131111333333000300330001111010'
TAPS = '0000101111'


def move(w, n):
    return ''.join(str((int(d)+n) % 5) for d in w)


def packet(i, j):
    k = (0, 2, 7, 8, 9)[j]
    return spell(0, move(BASIS[k:]+BASIS[:k], -i))


def second(a, b):
    return (a+b+(a >= 2)) % 5


def digit(a, q):
    return (q-a-(a >= 2)) % 5


def base(a, q):
    p, w = 0, '32'*(5*digit(a, q)+a)
    for _ in range(3):
        p, w = sweep(p, w)
    return p


def tag(a, q):
    _, u = sweep(q, move(TAPS, a))
    _, v = sweep(0, u)
    return int(v[-1])


def desired(flags, a, q):
    bit = int(flags[5*digit(a, q)+a])
    return (4*bit-tag(a, q)-base(a, q)) % 5


def row(flags, a):
    values = [desired(flags, a, q) for q in range(5)]
    k = 2*sum(values) % 5
    return [(v+2*(q < k)) % 5 for q, v in enumerate(values)]


@lru_cache(maxsize=64)
def program(flags):
    if len(flags) != 25 or set(flags)-set('01'):
        raise ValueError('expected 25 binary flags in order 0 through 24')
    pieces = []
    for a in range(5):
        values = row(flags, a)
        for j in range(4):
            pieces.append(packet(a, j)*(sum(values[:j+1]) % 5))
    return ''.join(pieces)+spell(0, TAPS)


def tape(flags, n):
    if n < 0:
        raise ValueError('expected a nonnegative input')
    return ''.join(SLOTS[int(x)] for x in '32'*n+program(flags))


def replay(flags, n):
    t, w = 0, tape(flags, n)
    yield t, w
    for _ in range(4):
        t, w = binary_sweep(t, w)
        yield t, w


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('n', type=int)
    parser.add_argument('--flags', default='0011010100010100010100010',
                        help='25 bits, indexed by the residue 0 through 24')
    args = parser.parse_args()
    for i, (t, w) in enumerate(replay(args.flags, args.n)):
        print(f'sweep {i}  commands {t:6d}  cells {len(w):5d}  tail {w[-20:]}')
    print(f'output {w[-3]}  expected {args.flags[args.n % 25]}')


if __name__ == '__main__':
    main()
