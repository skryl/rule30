#!/usr/bin/env python3
"""One raw input bit remains visible at speed 1/10 indefinitely."""
from argparse import ArgumentParser
from functools import lru_cache

from research.compass.overview.compass import stock
from research.compass.scanner.compass_scanner import boot, pack, restore
from research.compass.trip.compass_trip import apply, relay, stock_strip
from research.general.traveling_nand.front import tick


def phase(j, b):
    if j == 202:
        return b
    return stock(j if j < 200 else j-14)


def samples(count, b):
    """Read the three unknown bits after each ten-tick advance."""
    end = 202+11*count+3
    x = pack(phase(j, b) for j in reversed(range(202, end)))
    out = []
    for _ in range(count):
        out.append((0xb8 >> (x & 7)) & 1)
        x = (x << 14) | 9043
        for _ in range(10):
            x = tick(x)
        x >>= 5
    return out


def physical(count, b):
    """Direct Rule 30 run on the whole required cone."""
    x = pack(phase(j, b) for j in reversed(range(198-9*count, 207+11*count)))
    out = []
    for k in range(count):
        for i in range(10):
            if i == 4:
                out.append((x >> (9*(count-k))) & 1)
            x = tick(x)
    return out


def delay(minimum):
    """Find the first permitted delay for a positive-polarity active read."""
    s = samples(minimum+35, 1)
    return next(n for n in range(minimum, minimum+12) if s[22+n:24+n] == [0, 1])


def tap(n, target):
    t, size = 220+10*n, 2+9*n
    def edge(i, end):
        return pack(stock(i-size, u) for u in reversed(range(t))) | (end << t)
    head = bytearray(stock(-1-i) for i in range(size))
    return head+restore(boot(target), t+5, edge(0, 21), edge(1, 11))


@lru_cache(maxsize=4)
def prepare(n, op, full=False):
    t = 2783+2020*n
    rest = bytes(stock(-1-i-t, t) for i in range(24*t if full else 0))
    w = tap(n, stock_strip(820*n, 940*n, relay(81+119*n, op, rest)))
    assert len(w) == t+len(rest)
    while full and w and w[-1] == stock(-len(w)):
        w.pop()
    return bytes(w)


def active(n, op, b, full=False):
    left = prepare(n, op, full)
    t = 2783+2020*n
    if len(left) < t:
        left += bytes(stock(-1-i) for i in range(len(left), t))
    width = len(left)
    x = pack(left) | (pack(phase(j, b) for j in reversed(range(t+203))) << width)
    clock = 0
    for event, site, value in (
        (224+10*n, 224+n, 1-b), (225+10*n, 223+n, b),
        (1944+2020*n, 150, b), (1945+2020*n, 149, apply(op, b)),
        (t, 3, 1-apply(op, b)),
    ):
        for _ in range(clock, event):
            x = tick(x)
        clock = event
        assert (x >> (width+site-clock)) & 1 == value
        yield event, site, value


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--count', type=int, default=48)
    ap.add_argument('--minimum', type=int, help='Also consume the bit after at least this delay parameter')
    ap.add_argument('--op', choices=['0', '1', 'I', 'S'], default='S')
    ap.add_argument('--full', action='store_true', help='Build the full initial patch for the active read')
    args = ap.parse_args()
    if args.count < 0 or args.minimum is not None and args.minimum < 0:
        ap.error('Use nonnegative counts')
    words = []
    for b in range(2):
        s = samples(args.count, b)
        assert s == physical(args.count, b)
        words.append(s)
        print(f'bit {b}', ''.join(map(str, s)))
    assert words[0][:-1] == words[1][1:]
    for start in range(args.count-9):
        assert words[0][start:start+10] != words[1][start:start+10]
    if args.minimum is not None:
        n = delay(args.minimum)
        print('Selected delay', n)
        print('input tick site value')
        for b in range(2):
            for event in active(n, args.op, b, args.full):
                print(b, *event)


if __name__ == '__main__':
    main()
