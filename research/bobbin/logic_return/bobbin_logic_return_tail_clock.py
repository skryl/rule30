"""Necessary terminal conditions for arbitrary Bobbin echo clocks."""

from argparse import ArgumentParser
from functools import lru_cache
from itertools import product

from research.bobbin.logic_return.bobbin_logic_return_ages import UNIT
from research.bobbin.logic_return.bobbin_logic_return_tail_pulse import (
    advance, counts, row, shift,
)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send


def fronts(depth=10):
    """All divider histories that have not failed the cursor test."""
    pending = [('', row(3, UNIT*5))]
    for path, x in pending:
        if x == UNIT:
            yield path, x
        elif x.count('3') % 5 == 0:
            if len(path) == depth:
                yield path, x
            else:
                pending.extend((path+str(q), row(q, x)) for q in range(5))


def spell(displacement, image):
    """A representative terminal with the prescribed first-sweep behavior."""
    p = 0
    w = ''
    for d in map(int, image):
        w += '3'*((d-p) % 5)+'0'
        p = d
    return w+'3'*((displacement-p) % 5)


@lru_cache(maxsize=None)
def locked(a, b):
    start = a, b
    for _ in range(15):
        if any(shift(a, q) == shift(b, q) == 0 for q in range(4)):
            return False
        a, b = advance(a), advance(b)
    return (a, b) == start


def permits(t, path, x):
    """Recover the passive input phases by inverting the terminal."""
    y = '2'
    for q in map(int, path):
        if y.count('3') % 5:
            return False
        p = (q-t.count('3')) % 5
        y = row(p, y)
        exit_phase, out = send(p, tuple(map(int, t)))
        assert exit_phase == q
        t = ''.join(map(str, out))
    if y.count('3') % 5 or not t:
        return False
    if '3' in x+y+t or len(x) <= len(UNIT):
        return True
    return not locked(counts(x), counts(y))


def candidates(mass):
    """Surviving normalized terminal seeds. Each still needs a full return."""
    histories = list(fronts())
    assert {s[0] for s, _ in histories} == {'3', '4'}
    groups = [[(s, x) for s, x in histories if s.startswith(c)] for c in '34']
    for w in product('01234', repeat=mass):
        image = ''.join(w)
        for d in range(5):
            t = spell(d, image)
            if all(any(permits(t, s, x) for s, x in g) for g in groups):
                yield d, image


def main():
    ArgumentParser(description=__doc__).parse_args()
    print('divider prefixes', *(s for s, _ in fronts()))
    for mass in range(5):
        print('mass', mass, 'of', 5**(mass+1), 'survive', list(candidates(mass)))


if __name__ == '__main__':
    main()
