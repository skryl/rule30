"""Bound eastward motion of the westernmost Picket discrepancy.

Search adaptive prefix graphs for a height H guaranteeing that
the first discrepancy position plus H never increases.
"""

from argparse import ArgumentParser
from functools import cache
from collections import deque

from research.quick_library.steer_picket_vault.quick_library_steer_picket_vault import format_tree, pack


def stock(t, r):
    return (0x7d, 0x04, 0x0e, 0x13)[t % 4] >> (r % 7) & 1


@cache
def first(t, r, k, x):
    """Read k bits starting at the first discrepancy, then take one step."""
    a = (x << 2) | (stock(t, r-1) << 1) | stock(t, r-2)
    width = k + (x >> (k-1))
    y = ((2*a) ^ (a | a >> 1)) >> 1
    for j in range(width):
        if y >> j & 1 != stock(t+1, r-1+j):
            return (t+1) % 4, (r-1+j) % 7, width-j, y >> j, j-1
    return None


def root(t, r):
    return t, r, 1, 1-stock(t, r)


def child(v, b):
    t, r, k, x = v
    return t, r, k+1, x | b << k


def graph(nodes, branches, roots):
    incoming = [[] for _ in nodes]
    dest = [-1]*len(nodes)
    split = []
    for i, v in enumerate(nodes):
        if i in branches:
            for j in branches[i]:
                incoming[j].append((i, 0))
            continue
        outcome = first(*v)
        if outcome is None:
            split.append(i)
            continue
        t, r, k, x, advance = outcome
        j = roots[t, r]
        while j in branches and nodes[j][2] < k:
            j = branches[j][x >> nodes[j][2] & 1]
        incoming[j].append((i, advance))
        dest[i] = j
    return incoming, dest, split


def relax(edges, dest, branches):
    """Relax inequalities and split uncertain edges on positive cycles."""
    size = len(edges)
    todo = deque(range(size))
    active = [True]*size
    before = [-1]*size
    height = [0]*size
    while todo:
        for _ in range(24):
            if not todo:
                break
            for _ in range(len(todo)):
                i = todo.popleft()
                active[i] = False
                for j, cost in edges[i]:
                    z = height[i]+cost
                    if z <= height[j]:
                        continue
                    height[j], before[j] = z, i
                    if not active[j]:
                        todo.append(j)
                        active[j] = True
        seen = [-1]*size
        split = set()
        for i in range(size):
            p = i
            while p >= 0 and seen[p] < 0:
                seen[p] = i
                p = before[p]
            if p < 0 or seen[p] != i:
                continue
            start = p
            while True:
                if p not in branches and dest[p] in branches:
                    split.add(p)
                p = before[p]
                if p == start:
                    break
        if split:
            return height, sorted(split)
    return height, []


def generate():
    nodes = [root(t, r) for r in range(7) for t in range(4)]
    roots = {v[:2]: i for i, v in enumerate(nodes)}
    branches = {}
    while True:
        edges, dest, split = graph(nodes, branches, roots)
        if not split:
            height, split = relax(edges, dest, branches)
            if not split:
                break
        for i in split:
            branches[i] = len(nodes), len(nodes)+1
            nodes.extend(child(nodes[i], b) for b in (0, 1))

    def read(i):
        if i not in branches:
            return height[i]
        a, b = branches[i]
        return read(a), read(b)

    return {key: read(i) for key, i in roots.items()}


def cap(s):
    if isinstance(s, int):
        return s
    return max(map(cap, s))


def verify(trees):
    """Independently verify every complete input leaf and its output bound."""
    def visit(v, a):
        if not isinstance(a, int):
            visit(child(v, 0), a[0])
            visit(child(v, 1), a[1])
            return
        outcome = first(*v)
        if outcome is None or a < 0:
            raise ValueError("unresolved discrepancy")
        t, r, k, x, advance = outcome
        b = trees[t, r]
        for j in range(1, k):
            if isinstance(b, int):
                break
            b = b[x >> j & 1]
        if a < advance+cap(b):
            raise ValueError("eastward overrun")

    for t in range(4):
        for r in range(7):
            visit(root(t, r), trees[t, r])
    return max(map(cap, trees.values()))


def definitions(trees):
    return [f"def r{t}{r} : Tree := {format_tree(pack(trees[t, r]))}"
            for t in range(4) for r in range(7)]


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--lean", action="store_true", help="emit the rank definitions")
    args = cli.parse_args()
    trees = generate()
    h = verify(trees)
    if args.lean:
        print(*definitions(trees), sep="\n")
    else:
        print(f"Overall upper bound {h} cells. At a visit and pin, {cap(trees[0, 2])} cells.")
