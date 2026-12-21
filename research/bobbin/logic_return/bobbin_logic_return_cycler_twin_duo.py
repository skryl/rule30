"""Fixed-period frame tests for the five-rule source.

All calculations use the high positions of the literal binary FIFO.
A live transition targets another frame up to first-sweep equivalence.
A terminal transition needs only a different first marker.
"""
from itertools import product
from typing import NamedTuple

from .bobbin_logic_return_cycler_relay import block
from .bobbin_logic_return_fold import spell, sweep


class Frame(NamedTuple):
    front: str
    west: str
    middle: str
    east: str
    last: str

    def word(self, x, y):
        return self.front+self.west*x+self.middle+self.east*y+self.last

    def adjust(self, k, i, l, j):
        """Represent the original populations k*x+i and l*y+j."""
        return Frame(self.front, self.west*k, self.west*i+self.middle,
                     self.east*l, self.east*j+self.last)

    def normalize(self):
        return Frame(*(spell(*sweep(0, w)) for w in self))


class Move(NamedTuple):
    state: int
    write: int
    left: bool


CORNERS = tuple(product(range(2), repeat=2))
PLAIN = (1, 0, 1, 0)
EMPTY = Frame('', '', '', '', '')


def clock(h, f):
    """Compute the actual incoming and outgoing histories of the zero corner."""
    p, w = 4, '2'+f.word(0, 0)
    phases = ''
    for _ in range(h):
        phases += str(p)
        p, w = sweep(p, w)
    return phases, phases[1:]+str(p)


def images(h, f, live):
    """Return the four normalized images if the clock and marker pass."""
    if h < 1:
        return None
    s, t = clock(h, f)
    if live and t[-1] != '4':
        return None
    if not block(s, '2'+f.front)[1].startswith('2' if live else '1'):
        return None
    result = {}
    for x, y in CORNERS:
        out, word = block(s, '2'+f.word(x, y))
        if out != t:
            return None
        # The first emitted marker is fixed by the front alone.
        result[x, y] = sweep(0, word[1:]) if live else None
    return result


def passage(h, f, target):
    """None as target means the first undefined instruction."""
    z = images(h, f, target is not None)
    return z is not None and (target is None or all(
        z[x, y] == sweep(0, target.word(x, y)) for x, y in CORNERS))


def branches(k, f, d):
    for r, v in CORNERS:
        source = f.adjust(k, r, k, v)
        shape = ((1, 0, k*k, k*v+d.write) if d.left else (k*k, k*r+d.write, 1, 0))
        yield source, (d.state, r if d.left else v), shape


def passes(table, layout, k, h):
    """Table and layout have keys (state, head bit). Omitted moves halt."""
    return k >= 2 and h >= 1 and all(
        passage(h, f, layout[t].adjust(*shape) if t in table else None)
        for s, d in table.items()
        for f, t, shape in branches(k, layout[s], d))


TRANSLATE = [str.maketrans('01234', ''.join(str((a-p) % 5) for a in range(5)))
             for p in range(5)]


def solutions(x, y, k):
    return [q for q in range(5) if (x+q*k) % 5 == y]


def successors(h, f, k=1, i=0, l=1, j=0):
    """Enumerate all normalized live targets for positive slopes.

    Use the (1,1) output to recover the pieces, then compare all four.
    The slopes also constrain displacements modulo five. No bound on
    the literal length of a target is needed.
    """
    if k < 1 or l < 1 or i < 0 or j < 0:
        raise ValueError('expected positive slopes and nonnegative offsets')
    z = images(h, f, True)
    if z is None:
        return
    q, w = z[1, 1]
    x, y = k+i, l+j
    q0, base = z[0, 0]
    q1, west = z[1, 0]
    q2, east = z[0, 1]
    m, left = divmod(len(west)-len(base), k)
    n, right = divmod(len(east)-len(base), l)
    size = len(base)-m*i-n*j
    if min(m, n, size) < 0 or left or right or len(w) != size+x*m+y*n:
        return
    shifts = product(range(5), solutions(q0, q1, k), range(5), solutions(q0, q2, l))
    for p, u, r, v in shifts:
        a = (p+x*u) % 5
        b = (a+r) % 5
        c = (b+y*v) % 5
        if (q-c+p+i*u+r+j*v) % 5 != q0:
            continue
        for front in range(size, -1, -1):
            cursor = front+x*m
            unit = w[front:front+m].translate(TRANSLATE[p])
            for middle in range(size-front+1):
                end = cursor+middle
                g = Frame(spell(p, w[:front]), spell(u, unit),
                          spell(r, w[cursor:end].translate(TRANSLATE[a])),
                          spell(v, w[end:end+n].translate(TRANSLATE[b])),
                          spell((q-c) % 5, w[end+y*n:].translate(TRANSLATE[c])))
                if all(z[s, t] == sweep(0, g.word(k*s+i, l*t+j)) for s, t in CORNERS):
                    yield g


def reachable(table, start):
    """All live keys in the control graph, ignoring tape constraints."""
    todo = [(start, b) for b in range(2)]
    reached = set()
    while todo:
        s = todo.pop()
        if s in table and s not in reached:
            reached.add(s)
            todo.extend((table[s].state, b) for b in range(2))
    return reached


def layouts(table, start, loader, duration, k, h):
    """Propagate candidates from the two startup branches and check each back edge.

    Each new live key generates four more obligations. Encountering an
    assigned key only tests an equation, so a cycle never restarts recursion.
    """
    if reachable(table, start) != set(table):
        raise ValueError('unreachable live keys')
    if k < 2 or min(duration, h) < 1:
        return

    def extend(layout, todo):
        while todo:
            (t, f, key, shape), *todo = todo
            if key in table and key not in layout:
                for g in successors(t, f, *shape):
                    more = [(h, *b) for b in branches(k, g, table[key])]
                    yield from extend({**layout, key: g}, todo+more)
                return
            if not passage(t, f, layout[key].adjust(*shape) if key in layout else None):
                return
        yield layout

    yield from extend({}, [(duration, loader.adjust(1, 0, k, b), (start, b), PLAIN)
                           for b in range(2)])
