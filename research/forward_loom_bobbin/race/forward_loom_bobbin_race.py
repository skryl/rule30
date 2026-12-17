"""Clean delayed order comparison and a conditional write in Bobbin."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.forward_loom_bobbin.overview.forward_loom_bobbin import TABLE
from research.forward_loom_bobbin.depth.forward_loom_bobbin_depth import literal
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import State, load

EARLIER = str.maketrans({'0': '0', '1': '2', '2': '1', '3': '333033', '4': '333303'})
MARK = {str(r): '0'*d+'1'+'0'*(5-d) for r in range(5) for d in [(r+3) % 5]}
TARGET = '2222'
FLAG = '00000'


def lift(d, u):
    if d < 0:
        raise ValueError('negative depth')
    for _ in range(d):
        u = u.translate(EARLIER)
    return u


def guard(q, d, u):
    """Arm a pair of timers. Between their terminal runs the phase is q."""
    if not 0 <= q < 5:
        raise ValueError('invalid write phase')
    return lift(d, '3'*q) + u + lift(d, '3'*(5-q))


def race(i, j):
    """Only the two inner timers use i. Only the outer pairs use j."""
    a = guard(3, 2*i, '11111')
    return guard(3, 2*j+3, guard(2, 2*j+1, a))


def release(i, j, n):
    """Arm the independent output release at generation n."""
    if n < max(2*i+3, 2*j+4):
        raise ValueError('both timers must finish before release')
    return guard(4, n, race(i, j)) + lift(n+3, TARGET)


def pack(u):
    return load(''.join(MARK[r] for r in u) + '0000')


def focus(b):
    return ''.join(TABLE[int(r)] for r in (('23'*5 if b else '')+'1111'))


def mute(w):
    """Erase the third high in an arrived positive word."""
    if w != focus(True):
        raise ValueError('expected the 50-bit positive word')
    return w[:13]+'0'+w[14:]


class Outcome(NamedTuple):
    stamp: int
    focus: str
    first_empty: int | None


def finish(w):
    """Replay from the focus. Return the relative empty command or None."""
    seen = set()
    for t, tape, s in literal(w, 14):
        if not tape:
            return t
        if s in seen or (s.write == 4 and s.ones and 3 not in s.ones):
            return None
        seen.add(s)
    raise AssertionError('no termination certificate')


def replay(i, j, n):
    """Check both clocks and all later writes against the binary source."""
    seed = pack(release(i, j, n))
    for m, (t, w, s) in enumerate(literal(seed, n+5), -2):
        if m >= 0 and s.write != 0:
            raise AssertionError((m, 'non-neutral boundary', s.write))
        if m == n:
            # The surrounding release timers are now runs of 3.
            expected = '3333'+(FLAG if i <= j else '')+'3'+lift(3, TARGET)
            if s.ones != tuple(map(int, expected)):
                raise AssertionError((m, 'wrong comparison', s))
    if t % 5 or w != focus(i <= j):
        raise AssertionError(('wrong focus', t, w))
    delta = finish(w)
    if delta != (239 if i <= j else None):
        raise AssertionError(('wrong decision', delta))
    if delta is not None and finish(mute(w)) is not None:
        raise AssertionError('edited tape failed to survive')
    return Outcome(t, w, t+delta if delta is not None else None)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('i', type=int)
    parser.add_argument('j', type=int)
    parser.add_argument('--at', type=int, help='generation for the output release')
    args = parser.parse_args()
    n = max(2*args.i+3, 2*args.j+4) if args.at is None else args.at
    result = replay(args.i, args.j, n)
    print(f'release={n} focus command={result.stamp} bits={result.focus}')
    if result.first_empty is None:
        print('quiet periodic queue')
    else:
        print(f'first empty command={result.first_empty}')
        print('single edit at 13, permanently nonempty')


if __name__ == '__main__':
    main()
