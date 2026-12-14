"""Reproduce the rank certificate in Rule30/CenterLift.lean with Python 3.

Lean checks every required comparison independently.
"""
from itertools import permutations, product


def move(x, c):
    u = c ^ int(x % 3 != 0)
    v = u ^ int(x // 3 != 0)
    return (2 if u else int(x % 3 == 2)) + 3 * (2 if v else int(x // 3 == 2))


def scan(triple, bits):
    for b in bits:
        triple = tuple(move(x, b) for x in triple)
    return triple


def components(graph):
    """Tarjan's algorithm in reverse topological order."""
    discovery, low, stack, active = {}, {}, [], set()

    def visit(x):
        low[x] = discovery[x] = len(discovery)
        stack.append(x)
        active.add(x)
        for y in graph[x]:
            if y not in discovery:
                yield from visit(y)
                low[x] = min(low[x], low[y])
            elif y in active:
                low[x] = min(low[x], discovery[y])
        if low[x] == discovery[x]:
            group = set()
            while True:
                y = stack.pop()
                active.remove(y)
                group.add(y)
                if y == x:
                    break
            yield group

    for x in graph:
        if x not in discovery:
            yield from visit(x)


def solve():
    words = list(product(range(2), repeat=3))
    distinct = list(permutations(range(9), 3))
    graph = {}
    for x in distinct:
        for word in words:
            y = scan(x, word)
            if len(set(y)) == 3:
                graph.setdefault(x, []).append(y)
                graph.setdefault(y, [])
    for x in distinct:
        graph.setdefault(x, [])

    rank = {}
    for group in components(graph):
        value = max((rank[y] for x in group for y in graph[x] if y not in group), default=1)
        avoid = {rank[y] for x in group for b in range(9)
                 for y in ((b,) + x[:-1], x[1:] + (b,)) if y in rank}
        while value in avoid:
            value += 1
        rank.update(dict.fromkeys(group, value))

    for x in product(range(9), repeat=3):
        value = rank.get(x, 0)
        assert value <= 10
        assert all(rank.get(scan(x, word), 0) <= value for word in words)
        assert not value or all(rank.get(x[1:] + (d,), 0) != value for d in range(9))
    return sum(v << (4 * (a + 9 * b + 81 * c)) for (a, b, c), v in rank.items())


if __name__ == "__main__":
    print(hex(solve()))
