"""Replay physical Rule 30 light cones for the seven-tick wave examples.

Use --block n for either a single bit at 1788+15n or a pair of data
bits in a gate patch. --suffix toggles bits after the certified region.
"""
import argparse


SHAPES = (
    ('pair', 14, 0xfbd37, 2, 3, (1042, 1063, 1182, 1035)),
    ('parity', 21, 0xdf779, 15, 16, (1595, 1546, 1546, 1658)),
    ('inverse', 13, 0xefe03, 15, 20, (965, 965, 965, 1042)),
)


def cone(length, patch, off, suffix, guard):
    """Sites -origin .. origin+1, low bit to high bit."""
    origin = 15 * (1 + length // 15)
    copies = 2 * (origin // 15) + 1
    row = 0x2887 * (((1 << (15 * copies)) - 1) // ((1 << 15) - 1))
    row ^= patch << (origin + off)
    row ^= suffix << (origin + guard)
    return row, origin


def first(row, origin, tmax):
    for t in range(tmax + 1):
        if (row >> origin) & 3 == 2:
            return t
        row ^= (row >> 1) | (row >> 2)
        origin -= 1
    return None


def replay(n, suffix):
    goal = 9624 + 70 * n
    where = 1788 + 15 * n
    row, orig = cone(goal, 1, where, suffix, where + 1887)
    assert first(row, orig, goal) == goal
    assert first(*cone(goal, 0, 0, 0, 0), goal) is None
    print(f'single high at {where} first hit {goal}')
    for name, space, seed, p, q, dates in SHAPES:
        off = 15 * (n + 1 + space)
        guard = off + 15 * (space + 8)
        out = []
        for j, date in enumerate(dates):
            a, b = j % 2, j // 2
            mask = seed ^ (a << p) ^ (b << q)
            target = date + 70 * n
            row, orig = cone(target, mask, off, suffix, guard)
            assert (row >> (orig + off + p)) & 1 == a
            assert (row >> (orig + off + q)) & 1 == b
            time = first(row, orig, target)
            assert time == target
            out.append(time)
        print(f'{name} at {off+p}, {off+q} first hits (00, 10, 01, 11) {out}')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--block', type=int, default=0)
    ap.add_argument('--suffix', type=lambda s: int(s, 0), default=0)
    args = ap.parse_args()
    if min(args.block, args.suffix) < 0:
        ap.error('arguments must be nonnegative')
    replay(args.block, args.suffix)
