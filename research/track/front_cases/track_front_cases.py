"""Refine the tight waiting transitions into an acyclic finite graph.

A vertex (p, x) means that the first discrepancy has phase p and
x is the literal word starting there in order of increasing site.
"""
from collections import defaultdict
from functools import cache

from research.track.front.track_front import bit, potentials


@cache
def _weights():
    return potentials()


def charge(vertex):
    phase, bits = vertex
    return _weights()[8*phase+int(bits[1:4][::-1], 2)]


def terminal(vertex):
    p, s = vertex
    return (charge(vertex) >= 16 or
            (p == 2 and s[:4] in ("0110", "0101", "0111")) or
            (p == 124 and s.startswith(("0001", "000000"))))


def seeds():
    return {(p, str(1-int(bit(p)))+format(v, "03b")[::-1])
            for p in range(143) for v in range(8)}


def image(vertex):
    p, s = vertex
    x = [int(t) for t in bit(p-2)+bit(p-1)+s]
    y = "".join(str(a ^ (b | c)) for a, b, c in zip(x, x[1:], x[2:]))
    for j, c in enumerate(y):
        if c != bit(p+38+j):
            return j-1, y[j:]
    return len(y)-1, ""


def graph(vertices):
    by_phase = defaultdict(list)
    for i, (phase, _) in enumerate(vertices):
        by_phase[phase].append(i)
    edges = []
    for u in vertices:
        row = []
        if not terminal(u):
            p, _ = u
            r = charge(u)
            d, y = image(u)
            # Beyond r, displacement alone gives strict progress.
            for delta in ([d] if y else range(d, r+1)):
                for j in by_phase[(p+39+delta) % 143]:
                    v = vertices[j]
                    s = v[1]
                    if (delta+charge(v) == r and
                            (s.startswith(y) or y.startswith(s))):
                        row.append(j)
        edges.append(row)
    return edges


def cycles(edges):
    """Strong components containing at least one directed cycle."""
    stack = []
    active = set()
    seen = {}
    low = {}
    result = []

    def visit(u):
        low[u] = seen[u] = len(seen)
        stack.append(u)
        active.add(u)
        for v in edges[u]:
            if v not in seen:
                visit(v)
                low[u] = min(low[u], low[v])
            elif v in active:
                low[u] = min(low[u], seen[v])
        if low[u] == seen[u]:
            component = set()
            while True:
                v = stack.pop()
                component.add(v)
                active.remove(v)
                if v == u:
                    break
            if len(component) > 1 or u in edges[u]:
                result.append(component)

    for u in range(len(edges)):
        if u not in seen:
            visit(u)
    return result


def certificate():
    leaves = seeds()
    while True:
        vertices = sorted(leaves)
        edges = graph(vertices)
        groups = cycles(edges)
        if not groups:
            break
        old = len(leaves)
        for group in groups:
            for u in group:
                p, x = vertices[u]
                _, y = image(vertices[u])
                if any(v in group and len(vertices[v][1]) > len(y) for v in edges[u]):
                    leaves.remove((p, x))
                    leaves.update(((p, x+"0"), (p, x+"1")))
        if len(leaves) == old:
            raise ValueError("cycle requires no further bits")

    @cache
    def rank(u):
        if terminal(vertices[u]):
            return 0
        return 1+max((rank(v) for v in edges[u]), default=0)

    return {state: rank(u) for u, state in enumerate(vertices)}


def packed(cert):
    bank = [0]*1144

    def split(i, p, s):
        if (p, s) in cert:
            bank[i] = cert[p, s]
        else:
            pair = len(bank)
            bank.extend([0, 0])
            split(pair, p, s+"0")
            split(pair+1, p, s+"1")
            bank[i] = (pair << 7) + max(bank[pair] % 128, bank[pair+1] % 128)

    for p, s in sorted(seeds()):
        split(8*p+int(s[1:][::-1], 2), p, s)
    return sum(k << (19*i) for i, k in enumerate(bank))


if __name__ == "__main__":
    cert = certificate()
    print("prefixes", len(cert), "longest word", max(len(x) for p, x in cert))
    print("tight edges", sum(map(len, graph(sorted(cert)))))
    print("maximum rank", max(cert.values()))
    print("packed decision trees", hex(packed(cert)))
