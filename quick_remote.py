"""Replay a remote OR, a remote NAND and the stationary return.

Ordinary runs only set the initial row. In a separate comparison --edit
selects the three latch values, each changed at its one physical site.
The check also covers the two simpler circuits in QUICK_REMOTE.md.
"""
import argparse
from itertools import product

END = 800
TOKENS = {0x54 | (28 << 7): 0, 0x54 | (120 << 7): 1}


def wall(j):
    if j < 8:
        return (0x7D >> j) & 1
    return int((j - 8) % 7 != 1)


def orbit(x, captures, changes=None):
    origin = END + 7
    row = (x << (origin + 1)) | sum(wall(j) << (origin - j) for j in range(origin + 1))
    stamps = {t: (j, i) for i, (t, j) in enumerate(captures)}
    near, seen, low, first = [], [], [], None
    for t in range(END + 1):
        if t in stamps:
            j, i = stamps[t]
            pre = (row >> (origin+j)) & 1
            val = pre if changes is None else changes[i]
            row ^= (pre ^ val) << (origin+j)
            seen.append(pre)
        w = (row >> (origin - 6)) & 32767
        near.append(w)
        if 144 <= t < 280:
            low.append(row >> (origin-6) & ((1 << 39)-1))
        if first is None and w in TOKENS:
            first = (t, TOKENS[w])
        row ^= (row >> 1) | (row >> 2)
        origin -= 1
    assert first
    t, b = first
    gap = 8 if b else 16
    assert near[t+3] >> 8 & 1 == b
    assert near[t+7] >> 7 & 3 == b*3
    assert near[t+gap] >> 9 & 3 == b*3
    assert near[t+gap+7] >> 7 & 3 == (1-b)*3
    assert [n for n in range(1, 25) if near[t+n] & 255 == 0x54] == [gap, 24]
    return seen, first, low


def initial(v):
    return 0x83D162F5 | (v << 1)


def date(v, u, w, q, a, b):
    if v:
        row = (445, 485, 613, 573) if q else (445, 589, 445, 485)
    elif q:
        row = (493, 437, 709 if u or w else 773, 541)
    else:
        row = (429, 573 if u else 613, 437, 533)
    return row[2*a+b]


def remote(v, u, w, changes=None, suffix=0, verbose=False):
    x = initial(v) | (1 << 164) | (u << 171) | (w << 172) | (suffix << 781)
    q, a, b = changes if changes is not None else (u | w, v, 1-v*(u | w))
    points = [(7, 166), (163, 73), (274, 51)]
    seen, first, low = orbit(x, points, changes)
    assert seen == [u | w, v, 1-a*q]
    assert first == (date(v, u, w, q, a, b), b)
    if verbose:
        print(f'initial bits {v} at 2, {u} at 172, {w} at 173')
        for (t, j), val, set_to in zip(points, seen, (q, a, b)):
            edit = '' if val == set_to else f' changed to {set_to}'
            print(f'tick {t}, site {j} carries {val}{edit}')
        print(f'tick {first[0]}, first stationary report {first[1]}')
    return low


def check(suffix):
    control = remote(0, 0, 0)
    for v, u, w in product((0, 1), repeat=3):
        for edits in (None, *product((0, 1), repeat=3)):
            assert remote(v, u, w, edits, suffix) == control
    print('Far NAND passed all 8 ordinary runs and 64 comparisons.')
    for mode, u, v in product((0, 1), repeat=3):
        x = initial(v) | ((1874*mode) << 112) | (u << 155) | (suffix << 725)
        row = ((421, 541, 613, 533, 469, 717, 437, 533) if mode else
               (685, 485, 645, 717, 573, 477, 445, 485) if u else
               (533, 557, 525, 501, 413, 485, 445, 485))

        def op(m):
            return 1-m if mode else m | u

        for edits in (None, *product((0, 1), repeat=2)):
            a, b = edits if edits is not None else (v, op(v))
            seen, first, low = orbit(x, [(168, 55), (275, 35)], edits)
            assert seen == [v, op(a)]
            assert first == (row[4*v+2*a+b], b)
            assert low[:134] == control[:134]
    print('Remote OR and NOT passed 8 ordinary runs and 32 comparisons.')
    for v in range(2):
        x = initial(v) | (suffix << 757)
        for edits in (None, *product((0, 1), repeat=2)):
            a, b = edits if edits is not None else (v, v)
            seen, first, low = orbit(x, [(168, 55), (248, 47)], edits)
            assert seen == [v, a]
            times = (533, 453, 437, 501, 413, 733, 749, 485)
            assert first == (times[4*v+2*a+b], b)
            assert low == control
    print('The return line passed both ordinary runs and 8 comparisons.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true')
    parser.add_argument('--run', nargs=3, type=int, choices=(0, 1), metavar=('V', 'U', 'W'))
    parser.add_argument('--edit', nargs=3, type=int, choices=(0, 1), metavar=('Q', 'A', 'B'))
    parser.add_argument('--suffix', type=lambda z: int(z, 0), default=0)
    args = parser.parse_args()
    if args.suffix < 0:
        parser.error('the suffix must be nonnegative')
    if args.check:
        check(args.suffix)
    if args.run or not args.check:
        remote(*(args.run or (1, 0, 1)), args.edit, args.suffix, True)
