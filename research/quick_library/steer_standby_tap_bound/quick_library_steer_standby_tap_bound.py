"""Generate and verify the quiet-visit budget for Tap's particular western clock.

The generator discovers the certificate via finite prefix graphs.
The verifier only needs the 18 trees and the local Rule 30 equation.
Lean checks these same trees directly in the kernel.
"""
from argparse import ArgumentParser
from collections import Counter, deque

DRIVE = 0x35dfd
DEPTH = 60


def step(t, x, width):
    return (((x << 1) | (DRIVE >> t & 1)) ^ (x | (x >> 1))) & ((1 << width)-1)


def leaves():
    """Prune transient vertices, lifting the remaining graph one site at a time."""
    live = [set() for _ in range(18)]
    live[0] = {x for x in range(5, 1024, 8) if x != 0x3ad}
    for t in range(17):
        live[t+1] = {step(t, x | (b << 10), 10) for x in live[t] for b in (0, 1)}
    for k in range(10, DEPTH+1):
        if k > 10:
            live = [s | {x | (1 << (k-1)) for x in s} for s in live]
        vertices = {(t, x) for t in range(18) for x in live[t]}
        out = {q: set() for q in vertices}
        inc = {q: set() for q in vertices}
        for t, x in vertices:
            j = (t+1) % 18
            for b in (0, 1):
                y = step(t, x | (b << k), k)
                if y in live[j]:
                    out[t, x].add((j, y))
                    inc[j, y].add((t, x))
        while True:
            remove = {q for q in vertices if not inc[q] or not out[q]}
            if not remove:
                break
            for q in remove:
                for y in out[q]:
                    inc[y].discard(q)
                for y in inc[q]:
                    out[y].discard(q)
            yield from ((i, k, x) for i, x in remove)
            vertices -= remove
        if not vertices:
            return
        live = [set() for _ in range(18)]
        for i, x in vertices:
            live[i].add(x)
    raise ValueError("unresolved cycle")


def graph(words):
    """Join all compatible prefixes, including edges to shorter and longer leaves."""
    tree = {q: True for q in words}
    for t, k, x in words:
        while k:
            k -= 1
            x &= (1 << k)-1
            if (t, k, x) in tree:
                break
            tree[t, k, x] = False

    def children(t, k, x):
        kind = tree.get((t, k, x))
        if kind:
            yield t, k, x
        elif kind is False:
            yield from children(t, k+1, x)
            yield from children(t, k+1, x | (1 << k))

    def find(t, k, x):
        for i in range(k):
            q = t, i, x & ((1 << i)-1)
            if tree.get(q):
                yield q
                return
        yield from children(t, k, x)

    out = {}
    for t, k, x in words:
        # A final 1 masks the missing site. Otherwise the last output is free.
        n = k-1+(x >> (k-1))
        out[t, k, x] = list(find((t+1) % 18, n, step(t, x, n)))
    return out


def ceiling(out):
    """Count remaining ticks before leaving the quiet, unsealed region."""
    prev = {v: [] for v in out}
    for v, edges in out.items():
        for w in edges:
            prev[w].append(v)
    degree = Counter({v: len(edges) for v, edges in out.items()})
    dist = {v: 1 for v in out}
    queue = deque(v for v in out if not degree[v])
    seen = 0
    while queue:
        v = queue.popleft()
        seen += 1
        for u in prev[v]:
            dist[u] = max(dist[u], dist[v]+1)
            degree[u] -= 1
            if not degree[u]:
                queue.append(u)
    if seen != len(out):
        raise ValueError("unresolved cycle")
    return dist


def generate():
    ranks = ceiling(graph(list(leaves())))

    def make(t):
        level = {(k, x): r for (i, k, x), r in ranks.items() if i == t}
        default = 1023 if t else 0
        for k in range(DEPTH, 0, -1):
            for w, x in list(level):
                if w != k:
                    continue
                z = x & ((1 << (k-1))-1)
                if (k-1, z) in level:
                    continue
                level[k-1, z] = (level.pop((k, z), default),
                                 level.pop((k, z | (1 << (k-1))), default))
        return level[0, 0]
    return [make(t) for t in range(18)]


def child(tree, b):
    return tree if isinstance(tree, int) else tree[b]


def bounds(tree):
    if isinstance(tree, int):
        return tree, tree
    (a, b), (c, d) = map(bounds, tree)
    return min(a, c), max(b, d)


def verify(trees):
    """Check start, positivity and strict descent without using the search graph."""
    if len(trees) != 18:
        raise ValueError("frame length")
    for z in range(5, 1024, 8):
        if z == 0x3ad:
            continue
        tr = trees[0]
        for i in range(10):
            tr = child(tr, z >> i & 1)
        lo, hi = bounds(tr)
        if not 1 <= lo <= hi <= 594:
            raise ValueError("starting rank")
    for t, root in enumerate(trees):
        if t and bounds(root)[0] == 0:
            raise ValueError("zero rank between visits")

        def prove(a, b, left, center):
            if isinstance(a, int):
                if a in (0, 1023):
                    return
                if center:
                    b = child(b, left ^ 1)
                if bounds(b)[1] >= a:
                    raise ValueError("nondescending rank")
                return
            for right in (0, 1):
                prove(a[right], child(b, left ^ (center | right)), center, right)

        for c in (0, 1):
            prove(child(root, c), trees[(t+1) % 18], DRIVE >> t & 1, c)
    return 33


def encode(tree):
    if isinstance(tree, int):
        return tree
    a, b = map(encode, tree)
    n = a.bit_length()
    if n >= 65536:
        raise ValueError("tree overflow")
    return 1024+(((b << n) | a) << 16)+n


def definitions(trees):
    return [f"def r{j} : Tree := decode {DEPTH} {hex(encode(t))}"
            for j, t in enumerate(trees)]


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--lean", action="store_true", help="print the checked rank definitions")
    args = cli.parse_args()
    trees = generate()
    bound = verify(trees)
    if args.lean:
        print(*definitions(trees), sep="\n")
    else:
        print(f"Verified. At most {bound} quiet visits can precede a first low.")
