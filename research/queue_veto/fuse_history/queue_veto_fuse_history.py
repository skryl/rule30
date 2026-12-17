"""Regenerate the four-cell Flare certificate checked in Lean."""

from research.compass_queue.flare.compass_queue_flare import bit

PERIOD = 143
WIDTH = 4
SMALL = 3
LARGE = 13


def transitions():
    """Edges are (target, signed eastward displacement).

    For a long jump, retain each displacement through 12 and allow
    every local word. All farther jumps satisfy the past inequality
    automatically. Such a state cannot supply a bound on the future.
    """
    graph = []
    unbounded = set()
    for p in range(PERIOD):
        for suffix in range(8):
            x = [int(bit(p-2)), int(bit(p-1)), 1-int(bit(p))]
            x.extend((suffix >> i) & 1 for i in range(3))
            y = [a ^ (b | c) for a, b, c in zip(x, x[1:], x[2:])]
            first = next((i for i, q in enumerate(y)
                          if q != int(bit(p+38+i))), WIDTH)
            if first == WIDTH:
                unbounded.add(len(graph))
                sizes = range(SMALL, LARGE)
            else:
                sizes = (first-1,)
            known = sum(v << i for i, v in enumerate(y[first+1:]))
            free = min(3, first)
            graph.append([(8*((p+39+d) % PERIOD)+known+(w << (3-free)), d)
                          for d in sizes for w in range(1 << free)])
    return graph, unbounded


def certificate():
    graph, unbounded = transitions()
    future = [0]*len(graph)
    past = [0]*len(graph)
    while True:
        old = future.copy()
        for u, edges in enumerate(graph):
            if u in unbounded:
                continue
            future[u] = max(0, max(future[v]+d for v, d in edges))
            if future[u] > SMALL or any(v in unbounded for v, _ in edges):
                unbounded.add(u)
        if future == old and all(u in unbounded or all(v not in unbounded for v, _ in edges)
                                 for u, edges in enumerate(graph)):
            break
    while True:
        old = past.copy()
        for u in unbounded:
            for v, d in graph[u]:
                if v in unbounded:
                    past[v] = max(past[v], past[u]-d)
                    if past[v] > LARGE:
                        raise ArithmeticError("past bound exceeded")
        if old == past:
            break
    return [past[u] if u in unbounded else 17-future[u] for u in range(len(graph))]


def pack(values):
    return sum(k << (5*i) for i, k in enumerate(values))


if __name__ == "__main__":
    print(hex(pack(certificate())))
