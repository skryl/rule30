"""Discover a stroboscopic bound on nonstock visits before the first low.

Ranks are checked after generation independently of the graph search.
"""

from argparse import ArgumentParser

DEPTH = 55


def step(t, x, k):
    return ((2*x | (t == 0)) ^ (x | x >> 1)) % (1 << k)


def exceptional(v):
    t, k, x = v
    return t == 0 and (k < 10 or x % 1024 != 0x2fd)


def low(v):
    t, _, x = v
    return t == 0 and x % 8 != 5


def components(out):
    """Tarjan's SCC decomposition with explicit stack."""
    stack, active, ids, tags = [], set(), {}, {}
    for start in out:
        if start in ids:
            continue
        todo = [(False, start)]
        while todo:
            done, v = todo.pop()
            if done:
                tags[v] = min([tags[v]]+[tags[b] for b in out[v] if b in active])
                if tags[v] == ids[v]:
                    group = []
                    while True:
                        u = stack.pop()
                        active.remove(u)
                        group.append(u)
                        if u == v:
                            break
                    yield group
            elif v not in ids:
                tags[v] = ids[v] = len(ids)
                active.add(v)
                stack.append(v)
                todo.append((True, v))
                todo.extend((False, w) for w in out[v] if w not in ids)


def children(v):
    t, k, x = v
    return (t, k+1, x), (t, k+1, x | (1 << k))


def edges(v):
    t, k, x = v
    if low(v):
        return []
    a = ((t+1) % 4, k, step(t, x, k))
    if x >> (k-1):
        return [a]
    return [a, ((t+1) % 4, k, a[2] ^ (1 << (k-1)))]


def leaves():
    active = {(t, 3, x) for t in range(4) for x in range(8)}
    ends = set()
    for _ in range(3, DEPTH+1):
        out = {v: edges(v) for v in active}
        # Split only cyclic groups that can still reach a low or exit.
        live = set()
        expand = set()
        for v in active:
            out[v] = [w for w in out[v] if w in active]
        for g in components(out):
            if not (any(low(v) or len(edges(v)) > len(out[v]) or
                        any(w in live for w in out[v]) for v in g)):
                continue
            live.update(g)
            if any(exceptional(v) for v in g) and (len(g)>1 or g[0] in out[g[0]]):
                expand.update(g)
        ends |= active-expand
        if not expand:
            return ends
        active = {u for v in expand for u in children(v)}
    raise ValueError('graph not resolved')


def graph(words):
    split = set()
    for t, k, x in words:
        while k:
            k -= 1
            x &= (1 << k)-1
            v = (t, k, x)
            if v in split:
                break
            split.add(v)

    def visit(v):
        if v in words:
            yield v
        elif v in split:
            for u in children(v):
                yield from visit(u)
        else:
            t, k, x = v
            yield from visit((t, k-1, x % (1 << (k-1))))

    return {v: [u for w in edges(v) for u in visit(w)] for v in words}


def assign(out):
    """Zero is sealed. An exceptional live visit gets the next odd rank."""
    levels = {}
    for g in components(out):
        base = max([0]+[levels.get(u, 0) for v in g for u in out[v]])
        if any(low(v) for v in g):
            base = 1
        elif not base:
            pass
        elif any(exceptional(v) for v in g):
            if len(g) > 1 or g[0] in out[g[0]]:
                raise ValueError('live cycle at ' + str(g[0]))
            base = ((base+1)//2)*2+1
        elif any(v[0] == 0 for v in g):
            base = ((base+1)//2)*2
        levels.update((v, base) for v in g)
    return levels


def generate():
    levels = assign(graph(leaves()))

    def get(v):
        if v in levels:
            return levels[v]
        a, b = map(get, children(v))
        return (a, b)

    return compress([get((t, 0, 0)) for t in range(4)])


def compress(trees):
    """Combine siblings only when the shorter prefix certifies the same rank."""
    result = []
    for t in range(4):
        def collapse(a, b, left, center):
            if isinstance(a, int):
                return a
            lo, hi = [collapse(a[r], child(b, left ^ (center | r)), center, r)
                      for r in (0, 1)]
            if lo == hi and isinstance(lo, int):
                if t == 0 and lo == 1:
                    return lo
                target = child(b, left ^ 1) if center else b
                if max(numbers(target)) <= lo-(t == 0 and lo%2 == 1):
                    return lo
            return lo, hi
        result.append(tuple(collapse(trees[t][c], trees[(t+1)%4], int(t == 0), c)
                            for c in (0, 1)))
    return result


def child(tree, b):
    return tree if isinstance(tree, int) else tree[b]


def numbers(tree):
    if isinstance(tree, int):
        yield tree
    else:
        yield from numbers(tree[0])
        yield from numbers(tree[1])


def verify(trees):
    """Check all local inequalities without trusting the SCC search."""
    if len(trees) != 4:
        raise ValueError('phase count')
    bound = max(numbers(trees[0]))
    for z in range(1024):
        tr = trees[0]
        for i in range(10):
            tr = child(tr, z >> i & 1)
        for n in numbers(tr):
            if z%8 != 5:
                if n != 1:
                    raise ValueError('low starting rank')
            elif n and (n == 1 or z != 0x2fd and not n%2):
                raise ValueError('exceptional starting rank')
    for t, r in enumerate(trees):
        def prove(a, b, left, center):
            if isinstance(a, int):
                if t == 0 and a == 1:
                    return
                if center:
                    b = child(b, left ^ 1)
                if max(numbers(b)) > a-(t == 0 and a%2 == 1):
                    raise ValueError(('invalid rank step', t, a, max(numbers(b))))
                return
            for right in (0, 1):
                prove(a[right], child(b, left ^ (center | right)), center, right)
        for c in (0, 1):
            prove(child(r, c), trees[(t+1)%4], int(t == 0), c)
    return bound


def pack(t):
    """Pack small subtrees into numerals to keep the Lean source compact."""
    if isinstance(t, int):
        return t
    a, b = map(pack, t)
    if isinstance(a, int) and isinstance(b, int) and a.bit_length()+b.bit_length() < 4096:
        n = a.bit_length()
        return 1024+(((((b << n) | a) << 16)+n) << 10)+max(numbers(t))
    return f"(.node {max(numbers(t))} {format_tree(a)} {format_tree(b)})"


def format_tree(t):
    return f"(rankTree% {hex(t)})" if isinstance(t, int) else t


def definitions(trees):
    return [f"def r{i} : Tree := {format_tree(pack(t))}" for i, t in enumerate(trees)]


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--lean", action="store_true", help="print the four rank definitions")
    args = cli.parse_args()
    trees = generate()
    high = verify(trees)
    if args.lean:
        print(*definitions(trees), sep="\n")
    else:
        print(f"Maximum rank {high}. At most {(high-1)//2} exceptional visits.")
