"""Bound consecutive 011111 visits to Lookout, even with free eastern input."""
from functools import cache

from research.track.front.track_front import bit
from research.track.front_cases.track_front_cases import cycles


@cache
def images(n, w):
    """All outcomes of eleven ticks, supplying either eastern bit per tick."""
    mask = (1 << n)-1
    active = {w}
    for t in range(11):
        left = int(bit(1+39*t))
        active = {((left+2*u) ^ (u | (u >> 1))) & mask
                  for x in active for u in (x, x+(1 << n))}
    return [u for u in active if u % 64 == 62]


def refine():
    pool = {(6, 62)}
    # Only refine prefixes on a cycle. An acyclic vertex can remain a leaf.
    leaves = set()
    while pool:
        layer = sorted(pool)
        index = {value: i for i, (_, value) in enumerate(layer)}
        graph = [[index[v] for v in images(n, w) if v in index] for n, w in layer]
        active = {layer[i] for group in cycles(graph) for i in group}
        leaves.update(pool-active)
        pool = {(n+1, w+(v << n)) for n, w in active for v in (0, 1)}
    return leaves


def arcs(leaves):
    result = {}
    for n, w in leaves:
        row = set()
        for y in images(n, w):
            for m, v in leaves:
                if (y ^ v) % (1 << min(n, m)) == 0:
                    row.add((m, v))
        result[n, w] = row
    return result

def certificate():
    leaves = refine()
    graph = arcs(leaves)
    bank = [0]

    @cache
    def height(u):
        return 1+max((height(v) for v in graph[u]), default=0)

    def node(i, n, w):
        if (n, w) in leaves:
            bank[i] = height((n, w))
        else:
            j = len(bank)
            bank.extend([0, 0])
            node(j, n+1, w)
            node(j+1, n+1, w+(1 << n))
            bank[i] = (j << 8)+max(bank[j] % 256, bank[j+1] % 256)

    node(0, 6, 62)
    return bank


def packed(bank):
    return sum(x << (18*j) for j, x in enumerate(bank))


if __name__ == "__main__":
    table = certificate()
    print("nodes", len(table), "cap", table[0] % 256)
    print("certificate", hex(packed(table)))
