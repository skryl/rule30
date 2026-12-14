"""Regenerate the finite rank witnesses used by TidePlate and TideIndex.

This is a reproducibility aid. Lean checks the actual implications on
the physical rule without calling this script or trusting this search.
"""
from functools import cache
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]/'Rule30'
WORD = '110010100010010000010'


def material():
    row = list(map(int, WORD))
    table = [None]*42
    for t in range(2):
        for i, b in enumerate(row):
            table[(10*i-t) % 42] = b
        row = [row[i-1] ^ (row[i] | row[(i+1) % 21]) for i in range(21)]
    assert all(row[i] == table[(10*i-2) % 42] for i in range(21))
    return table


PLATE = material()


def bit(u):
    return PLATE[u % 42]


def packed(values, width):
    assert all(0 <= v < 1 << width for v in values)
    return sum(v << (i*width) for i, v in enumerate(values))


def plate_costs():
    """Weight 2 on the length forces a loss of at least one per step
    without a two-site extension. The phase tax is at most 15, so
    displacements of at least 9 need no constraint."""
    def moves(u):
        if bit(u-10):
            if bit(u) or not bit(u+10):
                yield 0
            if bit(u) or bit(u+10):
                yield from range(1, 9)
    tax = [0]*42
    while True:
        v = [max([0]+[3-2*d+tax[(u-1+10*d) % 42] for d in moves(u)])
             for u in range(42)]
        assert max(v) <= 15
        if v == tax:
            return tax
        tax = v


def update(u, x):
    z = 4*x + 2*bit(u-10) + bit(u-20)
    return z ^ ((z >> 1) | (z >> 2))


@cache
def line(u):
    return packed([bit(u-11+10*j) for j in range(42)], 1)


def losses():
    """Longest path on the graph that forbids shortening."""
    @cache
    def rank(u, low):
        best = 0
        for extension in range(4):
            x = 2*low+(1-bit(u))+16*extension
            y = update(u, x)
            d = (y ^ line(u)) & 7
            if d:
                s = (d & -d).bit_length()-1
                best = max(best, 1+rank((u+10*s-11) % 42, y >> (s+1) & 7))
        return best
    return [rank(u, x) for u in range(42) for x in range(8)]


# A node is (phase, known prefix in low bits, width including mismatch).
ROOTS = [(u, 1-bit(u), 1) for u in range(42)]


def children(node):
    u, x, w = node
    return (u, x, w+1), (u, x+(1 << w), w+1)


def high(node):
    u, x, w = node
    return w >= 3 and x & 7 == 1 and not bit(u) and bit(u-10) and bit(u+10)


def advance(node):
    u, x, w = node
    y = update(u, x) % (1 << w)
    diff = (y ^ line(u)) % (1 << w)
    if diff:
        s = (diff & -diff).bit_length()-1
        return (u+10*s-11) % 42, y >> s, w-s


def first(node):
    if high(node) or advance(node) is not None:
        yield node
    else:
        for part in children(node):
            yield from first(part)


def targets(leaves, node):
    """Include all matching cylinders, even if some cannot occur."""
    u, x, w = node
    for n in range(w, 0, -1):
        parent = u, x % (1 << n), n
        if parent in leaves:
            return [parent]

    def descend(v):
        if v in leaves:
            return [v]
        a, b = children(v)
        return descend(a)+descend(b)
    return descend(node)


def graph(leaves):
    return {k: [] if high(k) else targets(leaves, advance(k)) for k in leaves}


def cyclic(edges):
    """Tarjan's algorithm, retaining only nontrivial components and loops."""
    stamp, low, stack, live, result = {}, {}, [], set(), set()

    def visit(u):
        low[u] = stamp[u] = len(stamp)
        stack.append(u)
        live.add(u)
        for v in edges[u]:
            if v not in stamp:
                visit(v)
                low[u] = min(low[u], low[v])
            elif v in live:
                low[u] = min(low[u], stamp[v])
        if low[u] != stamp[u]:
            return
        component = []
        while True:
            v = stack.pop()
            live.remove(v)
            component.append(v)
            if v == u:
                break
        if len(component) > 1 or u in edges[u]:
            result.update(component)

    for u in edges:
        if u not in stamp:
            visit(u)
    return result


def ranks(edges):
    @cache
    def depth(u):
        return max((depth(v)+1 for v in edges[u]), default=0)
    return {u: depth(u) for u in edges}


def solve():
    leaves = {v for u in ROOTS for v in first(u)}
    while True:
        edges = graph(leaves)
        cycles = cyclic(edges)
        if not cycles:
            return ranks(edges)
        ambiguous = {v for v in cycles if len(edges[v]) > 1}
        assert ambiguous
        leaves -= ambiguous
        leaves.update(w for v in ambiguous for w in children(v))


def simplify(old):
    """Merge siblings only where all continuations meet the strict bound."""
    @cache
    def minimum(k):
        if k in old:
            return old[k]
        return min(map(minimum, children(k)))

    def trim(k):
        if k in old or high(k):
            yield k
            return
        goal = advance(k)
        if goal is not None and max(old[v] for v in targets(old, goal)) < minimum(k):
            yield k
            return
        for v in children(k):
            yield from trim(v)

    edges = graph({v for u in ROOTS for v in trim(u)})
    assert not cyclic(edges)
    return ranks(edges)


def forest():
    current = solve()
    while True:
        smaller = simplify(current)
        if smaller == current:
            break
        current = smaller
    assert (len(current), max(current.values()), max(v[2] for v in current)) == (2070, 171, 28)
    queue = ROOTS.copy()
    table = []
    for v in queue:
        if v in current:
            table.append(current[v])
        else:
            assert len(queue) % 2 == 0
            table.append(128*len(queue))
            queue.extend(children(v))
    return table


def check():
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 16384))
    files = [(ROOT/f'Tide{name}.lean').read_text() for name in ('Plate', 'Index')]
    constants = dict(re.findall(r'def (\w+) : Nat := (0x[0-9a-f]+)', '\n'.join(files)))
    lit = [next(i for i in range(6) if bit(u+10*i)) for u in range(42)]
    for name, witness, bits in [('stripe', PLATE, 1), ('nextOne', lit, 4),
                                ('budget', plate_costs(), 4), ('counter', losses(), 6),
                                ('forest', forest(), 20)]:
        assert hex(packed(witness, bits)) == constants[name], name
        print(f"{name} matches all {len(witness)} records")


if __name__ == '__main__':
    check()
