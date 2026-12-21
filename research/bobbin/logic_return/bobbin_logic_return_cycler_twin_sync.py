"""Candidate test for both edges of the stopped five-rule Bobbin cycle.

A take control is supplied after normalization at cursor four. Recover
the two head controls from its own descendants and test all nine
transitions with the original phase paths and four-corner criterion.
Successful stopped transitions would still need the live table.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.logic_return.bobbin_logic_return_cycler_twin import (
    Control, Op, block, checks, paths, sweep,
)
from research.bobbin.logic_return.bobbin_logic_return_cycler_twin_fold import (
    STAIR, core, head, take,
)
from research.bobbin.logic_return.bobbin_logic_return_fold import spell

POP = Op(1, 0, False)


def move(k, w):
    return ''.join(str((int(i)+k) % 5) for i in w)


def stair(n):
    return ('02413' * ((n+4)//5))[:n]


def install(v):
    """Spell a normalized control. Its three exit phases at 4 are 4, 4, 0."""
    return Control(*(spell(d, move(1, w)) for d, w in zip((0, 0, 1), v)))


def normalized(c):
    out = [sweep(4, w) for w in c]
    if [q for q, _ in out] != [4, 4, 0]:
        raise ValueError('control needs the three prescribed first displacements')
    return Control(*(w for _, w in out))


def recover(p, rev):
    """Undo the active trim when the front shift is zero and at most six labels were trimmed."""
    w = rev[::-1]
    q = w.count('3') % 5
    n = 0 if q == 0 else 6 if q == 3 else (2, 4, 1, 3, 5)[p]
    candidate = w + STAIR[25-n:]
    if candidate.count('3') % 5 or core(True, 4, candidate) != (p, rev):
        return None
    return candidate


def from_seed(s, seed):
    source, target = take(s)
    q, w = block(source+'4', seed)
    if q[:-1] == target:
        return recover(*core(True, int(q[-1]), w))
    return None


def reverse(history, suffix):
    """Recover the child suffix and incoming phases from the outgoing ones."""
    entering = []
    for q in map(int, history):
        p = (q-suffix.count('3')) % 5
        entering.append(str(p))
        suffix = sweep(p, suffix)[1]
    return ''.join(entering), suffix


class Edge(NamedTuple):
    left: str
    right: str

    @property
    def sizes(self):
        return len(self.left)-len(self.left.rstrip('0')), len(self.right)-len(self.right.lstrip('0'))

    @property
    def cores(self):
        return self.left.rstrip('0'), self.right.lstrip('0')


def edge(r, suffix, prefix):
    """Move outward in both directions from the active register cut."""
    _, q = head(True, r)
    return Edge(reverse(q, suffix)[1], block(q, stair(r)+move(2*r, prefix))[1])


def compatible(edges, high=False):
    """Possible passive widths t at the shared cut. Unknown outer ends can emit more."""
    widths = set(range(9))
    longest_left = longest_right = ''
    for r, pair in enumerate(edges):
        left, right = pair.cores
        if not (left.endswith(longest_left) or longest_left.endswith(left)):
            return set()
        if not (right.startswith(longest_right) or longest_right.startswith(right)):
            return set()
        longest_left = max(left, longest_left, key=len)
        longest_right = max(right, longest_right, key=len)
        seen = sum(pair.sizes) - 25*r - 1 - int(high)
        widths = {t for t in widths if seen == t or (seen < t and not (left and right))}
    return widths


def split(front, empty, extra):
    """Recover the passive cut once from the two successive output sizes."""
    if not empty.startswith(front) or len(extra) != len(empty)+1:
        return None
    cut = next((i for i, (x, y) in enumerate(zip(empty, extra)) if x != y), len(empty))
    if cut < len(front) or extra != empty[:cut]+'0'+empty[cut:]:
        return None
    return Control(front, empty[len(front):cut], empty[cut:])


def pop_image(v, s, x):
    """Normalized push layout after popping 25x+s at the second register."""
    n = 25*x+s
    w = v.front+v.mid+stair(n)+move(2*n, v.last)
    (source, _), _, (_, target) = paths(False, s, POP)
    q, result = block(source[1:]+'4', w)
    return result if q == target[1:]+'0' else None


def successor(v, s):
    """Derive the head rather than search an independent word."""
    front = from_seed(s, v.front.rstrip('0'))
    if front is None:
        return None
    empty, extra = (pop_image(v, s, x) for x in range(2))
    if empty is None or extra is None:
        return None
    return split(front, empty, extra)


def cycle(v):
    """Return the two literal head controls only after all original checks."""
    t = len(v.front)-len(v.front.rstrip('0'))
    t += len(v.mid+v.last)-len((v.mid+v.last).lstrip('0'))
    if t > 8:
        return None
    heads = [successor(v, s) for s in range(3)]
    if None in heads or heads[0] != heads[1]:
        return None
    seen = None
    for digit, c in enumerate(heads[::2], start=1):
        for r in range(3):
            q, expected = head(True, r)
            if block(q, c.front)[0] != expected:
                return None
            pair = edge(r, c.front, c.mid+c.last)
            if sum(pair.sizes) != t+25*r+digit:
                return None
            if seen is None:
                seen = v.front.rstrip('0'), (v.mid+v.last).lstrip('0')
            if pair.cores != seen:
                return None
    raw = install(v)
    literal = tuple(map(install, heads[::2]))
    for s in range(3):
        if not checks(False, s, POP, raw, literal[s == 2]):
            return None
    for digit, c in enumerate(literal, start=1):
        for r in range(3):
            if not checks(True, r, Op(625, 25*r+digit, True), c, raw):
                return None
    return literal


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('words', nargs='+', help='normalized take front, middle and last, or two edge fragments')
    parser.add_argument('--high', action='store_true', help='use digit two for the edge test')
    a = parser.parse_args()
    if any(set(w)-set('01234') for w in a.words):
        parser.error('expected digits 0 through 4')
    if len(a.words) == 2:
        out = [edge(r, *a.words) for r in range(3)]
        print('Matching at left and right', [e.sizes for e in out])
        print('Possible common t', sorted(compatible(out, a.high)))
    elif len(a.words) == 3 and not a.high:
        result = cycle(Control(*a.words))
        print('Passes stopped cycle', result is not None)
        if result is not None:
            print(*result, sep='\n')
    else:
        parser.error('supply two edge fragments or three normalized take fields')


if __name__ == '__main__':
    main()
