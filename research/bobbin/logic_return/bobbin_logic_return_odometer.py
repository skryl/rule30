"""Base-five addition by one recurring word and a literal five-way read."""
from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return import SLOTS, sweep
from research.forward_loom_bobbin.drift.forward_loom_bobbin_drift import convert
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import SOURCE, scan
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


def digits(word):
    return tuple(map(int, word))


UNIT = digits('2301230')
PAIR = digits('01')
ROWS = tuple(map(digits, (
    '00122024441114444332430144220',
    '21121024441114444332430144220',
    '43223132441414444334430144220',
    '13424134441044444340031144220',
    '30421444441401444302122124220',
)))
PAIR_ROWS = tuple(digits('4220')+s[:-4] for s in ROWS)
BLOCK = digits('1132233044002112243344100')
ROUTE = ROWS[0][1:]
SKIP = (0, 2, 1, 1, 2)
EXAMPLE = (2, 0, 3, 4, 1)


def encode(k, x, rows=ROWS, waits=None):
    """Return the k low digits of x as a cursor history, low digit first."""
    if min(k, x) < 0:
        raise ValueError('expected nonnegative width and address')
    if waits is None:
        waits = (0,)*k
    if len(waits) != k or any(m < 0 for m in waits):
        raise ValueError('expected one nonnegative delay per digit')
    return sum(((0,)*(2*m)+rows[x//5**i % 5] for i, m in enumerate(waits)), ())


def addition(k, x, n, pair=False, waits=None):
    """Supply a history to the unit, checking all exits and the entire carry."""
    if min(k, x, n) < 0 or x >= 5**k:
        raise ValueError('expected an in-range address and nonnegative addend')
    if waits is not None and not pair:
        raise ValueError('variable delays apply to the pair encoding')
    rows, unit = (PAIR_ROWS, PAIR) if pair else (ROWS, UNIT)
    out, tail = drive(encode(k, x, rows, waits), unit*n)
    carry, address = divmod(x+n, 5**k)
    if out != encode(k, address, rows, waits) or tail != unit*carry:
        raise AssertionError('incorrect address or carry')
    return address, carry


@cache
def controller(table):
    """Neither this header nor this probe depends on the unary operand."""
    if len(table) != 5 or any(i not in range(5) for i in table):
        raise ValueError('expected five digits from 0 through 4')
    header = convert((0,)+ROUTE, ROUTE+(0,), (0, 1))
    bank = ()
    for j in range(5):
        i = 3*j % 5
        amount = (table[i]-SKIP[j]-j-BLOCK[:5*i].count(3)) % 5
        d = (3-j) % 5
        bank += ((3,)*d+(0,)+(3,)*(5-d))*amount
    return header, convert(ROUTE, ROUTE, bank)


def install(table, n):
    if n < 0:
        raise ValueError('negative input')
    left, right = controller(tuple(table))
    return ''.join(SLOTS[i] for i in left+BLOCK*n+right)


class Report(NamedTuple):
    length: int
    quotient: int
    commands: tuple[int, int]
    phases: tuple[int, int]
    appendants: tuple[str, str]


def run(table, n):
    """Apply every binary appendant up to both generated highs."""
    word = install(table, n)
    size = len(word)
    t = 0
    for _ in range(29):
        t, word = sweep(t, word)
    state = scan(t, word)
    prefix = (0, 1)+BLOCK*(n//5)+BLOCK[:5*(n % 5)]
    if state.ones[:len(prefix)] != prefix:
        raise AssertionError('wrong quotient or partial block')
    heights = []
    for _ in range(2):
        t, word = sweep(t, word)
        heights.append(t+word.index('1'))
    phases = tuple(h % 5 for h in heights)
    if phases != (2*n % 5, table[n % 5]):
        raise AssertionError('programmed rule was not selected')
    return Report(size, n//5, tuple(heights), phases, tuple(SOURCE.rules[i] for i in phases))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--start', type=int, default=10)
    parser.add_argument('--table', type=digits, default=EXAMPLE)
    args = parser.parse_args()
    for n in range(args.start, args.start+5):
        print(n, run(args.table, n))


if __name__ == '__main__':
    main()
