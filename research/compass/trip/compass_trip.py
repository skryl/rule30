#!/usr/bin/env python3
"""One site, unbounded excursions, and a physical return. No edits during the run."""
from argparse import ArgumentParser
from functools import lru_cache

from research.compass.overview.compass import stock
from research.compass.feedback.compass_feedback import inverse
from research.compass.scanner.compass_scanner import boot, pack, restore
from research.compass.write.compass_write import flags
from research.general.traveling_nand.front import tick


def apply(op, b):
    replace, datum = flags(op)
    return datum if replace else datum ^ b


def duration(n):
    return 6940 + 2020*n


def stock_strip(t, r, w):
    assert (11*t-r) % 101 == 0
    return bytearray(stock(-1-i) for i in range(r)) + inverse(w, t, -r)


def relay(k, op, w):
    """The last two incoming rays encode the final unary operation."""
    replace, datum = flags(op)
    r, t = 78+9*k, 71+10*k
    head = bytearray(stock(-1-i) ^ (4 <= i <= 6) for i in range(r-2))
    mid = [stock(1-r, j) ^ replace for j in range(t+1)]
    low = [datum ^ replace]
    for j in reversed(range(t)):
        low.append(low[-1] ^ (mid[j] | stock(2-r, j)))
    head.extend((mid[0], low[-1]))
    return head + restore(boot(w), t+1, pack(low), pack(reversed(mid)))


def trip(n, op, w):
    w = stock_strip(820*n, 940*n, relay(195+15*n, op, w))
    w = bytearray([0]) + inverse(boot(w), 671, -1, toggle=1)
    # All three middle strips have the same stock phase at their joins.
    w = stock_strip(1050*n+1640, 945*n+1880, w)
    w = stock_strip(931, 1252, w)
    for j in range(16):
        w[j] ^= (12487 >> (15-j)) & 1
    return w


@lru_cache(maxsize=4)
def prepare(slots, full=False):
    """Bits in order from 148 leftwards. A crop covers the entire trip."""
    total = sum(duration(n) for n, op in slots)
    t = total+838
    width = 24*t if full else 0
    w = bytes(stock(-1-d-t, t) for d in range(width))
    for n, op in reversed(slots):
        w = trip(n, op, w)
    w = boot(w)
    assert len(w) == width+total+987
    if full:
        while w and w[-1] == stock(149-len(w)):
            w.pop()
    return bytes(w)


def seed(slots, b, right=0, full=False):
    left = prepare(slots, full)
    x = pack(left) | ((b+2*right) << len(left))
    return len(left), x


def replay(slots, b, right=0, full=False):
    width, x = seed(slots, b, right, full)
    total = sum(duration(n) for n, op in slots)
    if width < total + 987:
        pad = bytes(stock(148-i) for i in range(width, total+987))
        x = (x << len(pad)) | pack(pad)
        width += len(pad)
    t = 0
    for n, op in slots:
        assert (x >> (width-t)) & 1 == b
        m, d = flags(op)
        output = apply(op, b)
        mark = -121+82*n
        gate = 109+105*n
        start = t
        for delay, site, size, value in (
            (1769+820*n, mark, 1, 1-b),
            (4079+1050*n, gate-1, 3, 1+4*(1-b)),
            (4080+1050*n, gate, 1, b),
            (duration(n)-1, 148, 3, (d^m)+2*m+4*b),
            (duration(n), 149, 1, output),
        ):
            for _ in range(start+delay-t):
                x = tick(x)
            t = start + delay
            actual = (x >> (width+site-149-t)) & ((1 << size)-1)
            assert actual == value, (t, site, actual, value)
        yield start, n, b, mark, gate, t, op, output
        b = output


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('program', nargs='*', default=['0I', '1S'],
                    help='Distance followed by S (copy), I (flip), 0 or 1')
    ap.add_argument('--bit', type=int, choices=[0, 1], default=1)
    ap.add_argument('--right', type=int, default=0)
    ap.add_argument('--full', action='store_true', help='Build the complete phase-correct patch')
    args = ap.parse_args()
    slots = tuple((int(z[:-1]), z[-1]) for z in args.program)
    if args.right < 0 or any(n < 0 or op not in 'SI01' for n, op in slots):
        ap.error('Use nonnegative distances, valid commands and a nonnegative right word')
    print('tick  distance  bit  marker-site  query-site  return-tick  op  result')
    for data in replay(slots, args.bit, args.right, args.full):
        print(*data)
    if args.full:
        print('First prepared site', 149-len(prepare(slots, True)))


if __name__ == '__main__':
    main()
