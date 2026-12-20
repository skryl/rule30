"""Two regenerating registers followed by a Boolean table on their new values.

The right clock is preloaded for the requested number of periods. No
commands or decisions are injected while the binary queue is running.
"""
from argparse import ArgumentParser
from functools import lru_cache

from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import convert
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan

from .bobbin_logic_return import SLOTS, sweep as binary_sweep
from .bobbin_logic_return_cut_sensor import TAPS, packet, tag
from .bobbin_logic_return_fold import spell, sweep

A = '233413434402403400101013412402301010103440'
B = '02302113234024034024044101013430112124124120023343232132334104012123234331212302313132334312301122112404040'
C = '40140123232003401304010444102312121'
D = '344433012101230123120134030040404023112323012301232323012303412402244342433340404023340240240403340403400130112412230'
H = '122420'
EXIT = H[1:]+H[0]
CARRY = ''.join(str(int(i+j >= 5)) for j in range(5) for i in range(5))


def left(m):
    return A+'1'*m+B


def right(n):
    return C+'2'*n+D


def digits(text):
    return tuple(map(int, text))


def values(k, m, n):
    return m+3*k+3, n+3*k


def address(i, j):
    """Run the four read sweeps on the residue representative."""
    w = right(i)+left(j)
    p, w = sweep(1, w)
    if p != 1:
        raise AssertionError('tap entry')
    a, w = sweep(3, w)
    q, w = sweep(a, w)
    z, _ = sweep(q, w)
    return a, q, z


@lru_cache(maxsize=32)
def stage(flags):
    if len(flags) != 25 or set(flags)-set('01'):
        raise ValueError('supply 25 bits in order i+5*j')
    table = {}
    for i in range(5):
        for j in range(5):
            a, q, z = address(i, j)
            table[a, q] = (4*int(flags[i+5*j])-z-tag(a, q)) % 5
    pieces = []
    for a in range(5):
        row = [table[a, q] for q in range(5)]
        k = 2*sum(row) % 5
        charges = [(r+2*(q < k)) % 5 for q, r in enumerate(row)]
        for j in range(4):
            pieces.append(packet(a, j)*(sum(charges[:j+1]) % 5))
    return ''.join(pieces)+spell(0, TAPS)


def clock(k, flags):
    return ''.join(map(str, convert(digits(H*k+'1221'), digits(EXIT*k+'2213'),
                                    digits(stage(flags)))))


def tape(k, m, n, flags=CARRY):
    if min(k, m, n) < 0:
        raise ValueError('use nonnegative counts and periods')
    stock = left(m)+right(n)+clock(k, flags)
    return ''.join(SLOTS[int(c)] for c in stock)+'0'


def replay(k, m, n, flags=CARRY):
    t, w = 0, tape(k, m, n, flags)
    yield 0, t, w
    for i in range(1, 6*k+9):
        t, w = binary_sweep(t, w)
        yield i, t, w


def verify(k, m, n, flags=CARRY):
    for i, t, w in replay(k, m, n, flags):
        if i <= 6*k+3 and i % 3 == 0:
            r = i//6
            p, stock = scan(t, w)
            prefix = left(m+3*r)+right(n+3*r) if i % 6 == 0 else right(m+3*r+3)+left(n+3*r)
            if stock[:len(prefix)] != digits(prefix) or p != (4 if i % 6 and i < 6*k+3 else 1):
                raise AssertionError(f'register mismatch at sweep {i}')
    x, y = values(k, m, n)
    if w[-3] != flags[x % 5+5*(y % 5)]:
        raise AssertionError('wrong output')
    return i, t, w


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('k', type=int, help='full periods')
    parser.add_argument('m', type=int, help='first register')
    parser.add_argument('n', type=int, help='second register')
    parser.add_argument('--flags', default=CARRY, help='25 bits, default base-five addition carry')
    args = parser.parse_args()
    i, t, w = verify(args.k, args.m, args.n, args.flags)
    x, y = values(args.k, args.m, args.n)
    print(f'registers {x} and {y}, address ({x%5},{y%5})')
    print(f'sweeps {i}, commands {t}, last cells {w[-20:]}, output {w[-3]}')


if __name__ == '__main__':
    main()
