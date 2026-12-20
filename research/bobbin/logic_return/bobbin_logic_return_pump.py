"""Witnesses against a common eventual prefix period on the five-rule source."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_tail_trio import UNIT
from research.bobbin.logic_return.bobbin_logic_return_tail_trio_end import replay
from research.bobbin.logic_return.bobbin_logic_return_valuation import PROGRAM, STRIP

BLOCK = ''.join('0'*int(i)+'1'+'0'*(4-int(i)) for i in UNIT)


class Witness(NamedTuple):
    first: int
    last: int
    copies: int


def witness(d, n, period):
    """Same fixed suffix, opposite answers, and a gap of 1–4 periods."""
    if d < 1 or n < 0 or not 0 < period < 5**d:
        raise ValueError('require d ≥ 1, n ≥ 0 and 0 < period < 5^d')
    unit = period
    while unit % 5 == 0:
        unit //= 5
    copies = (3*pow(unit, -1, 5)) % 5
    first = 5**d*(5*n+1)+3
    return Witness(first, first+copies*period, copies)


def classify(d, count):
    """Read the Strip instructions on the promised residue classes."""
    if count < 0 or d < 0:
        raise ValueError('negative count or depth')
    for _ in range(d+1):
        x, low = divmod(count, 5)
        if low == 3:
            count = x+3
        elif low in (1, 4):
            return low == 4
        else:
            raise ValueError('unsupported low digit')
    raise ValueError('depth exhausted')


def binary(d, sample, exhaust=True):
    """Replay both complete binary tapes, with an optional terminal swap."""
    program = PROGRAM
    if not exhaust:
        row = tuple((op, target if op is not None else not target)
                    for op, target in PROGRAM[STRIP])
        program = PROGRAM[:STRIP]+(row,)
    reports = tuple(replay(count, d+1, program, STRIP) for count in sample[:2])
    a, b = reports
    if (a.stop, b.stop) != (exhaust, not exhaust):
        raise AssertionError('unexpected binary results')
    if a.bits-len(BLOCK)*a.count != b.bits-len(BLOCK)*b.count:
        raise AssertionError('inconsistent fixed suffix lengths')
    return reports


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--depth', type=int, default=1,
                        help='parameter d, using d+1 calls')
    parser.add_argument('--n', type=int, default=0)
    parser.add_argument('--period', type=int, default=1)
    parser.add_argument('--swap', action='store_true', help='exchange the two exits')
    parser.add_argument('--binary', action='store_true',
                        help='replay the full binary source, costly above depth 1')
    args = parser.parse_args()
    w = witness(args.depth, args.n, args.period)
    print(f'Prefix block {BLOCK}')
    print(f'Gap {w.copies} × {args.period} blocks')
    for count in w[:2]:
        result = classify(args.depth, count) != args.swap
        print(count, 'blocks', 'exhaust' if result else 'stay live')
    if args.binary:
        reports = binary(args.depth, w, not args.swap)
        for report in reports:
            print(report)
        print(f'Fixed suffix of {reports[0].bits-len(BLOCK)*w.first} bits')


if __name__ == '__main__':
    main()
