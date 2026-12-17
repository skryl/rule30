"""Verify or reconstruct the certificate for paired control writes."""
import argparse
import re
from collections import deque

from research import REPO_ROOT
from research.general.lamp_cross.lamp_cross import indicator, ready
from research.general.lamp_nand.lamp_nand import (
    child, children, collapse, definitions, graph, numbers, parse, shrink, step,
)
from research.quick_library.steer_standby_tap_bound.quick_library_steer_standby_tap_bound import ceiling


def quiet():
    """Every admissible prefix without an announced pair."""
    return {x for x in range(8192) if ready(x) and indicator(x) is None}


def leaves():
    """Extend only prefixes with both a predecessor and a successor."""
    silent = quiet()
    active = {(t, x) for t in range(8) for x in range(8)}
    ordinary, terminal = [], []
    for k in range(3, 35):
        if k <= 13:
            allowed = {x % (1 << k) for x in silent}
            stop = {(t, x) for t, x in active if not t and x not in allowed}
            terminal.extend((t, k, x) for t, x in stop)
            active -= stop
        out = {q: set() for q in active}
        inc = {q: set() for q in active}
        for t, x in active:
            for b in (0, 1):
                dest = (t+1) % 8, step(t, x | b << k, k)
                if dest in active:
                    out[t, x].add(dest)
                    inc[dest].add((t, x))
        remove = deque(q for q in active if not out[q] or not inc[q])
        while remove:
            q = remove.popleft()
            if q not in active:
                continue
            active.remove(q)
            ordinary.append((q[0], k, q[1]))
            for s in out[q]:
                inc[s].discard(q)
                if not inc[s]:
                    remove.append(s)
            for s in inc[q]:
                out[s].discard(q)
                if not out[s]:
                    remove.append(s)
        if not active:
            return ordinary, terminal
        active |= {(t, x | 1 << k) for t, x in active}
    raise ValueError("unresolved recurrence")


def generate():
    ordinary, terminal = leaves()
    ticks = ceiling(graph(ordinary))
    levels = {v: 2*((ticks[v]+7)//8)+int(v[0] == 0) for v in ordinary}
    levels.update((v, 1) for v in terminal)

    def node(v):
        return levels[v] if v in levels else tuple(node(q) for q in children(v))

    trees = collapse([node((t, 0, 0)) for t in range(8)])
    while True:
        old = trees[:]
        for t in range(8):
            shrink(0, trees, t)
        if trees == old:
            return trees


def stored():
    text = (REPO_ROOT / "Rule30" / "LampCrossRanks.lean").read_text()
    data = dict(re.findall(r"^def r([0-7]) : Tree := (.*)$", text, re.MULTILINE))
    return [parse(data[str(i)]) for i in range(8)]


def verify(trees):
    """Check every possible transition, independently of the search graph."""
    if len(trees) != 8:
        raise ValueError("phase count")
    for x in quiet():
        tree = trees[0]
        for i in range(13):
            tree = child(tree, x >> i & 1)
        if any(n % 2 == 0 or n < 3 or n > 131 for n in numbers(tree)):
            raise ValueError("bad initial rank")
    for t, tree in enumerate(trees):
        if t and any(n < 2 or n % 2 for n in numbers(tree)):
            raise ValueError("bad interior rank")

        def prove(a, b, left, center):
            if isinstance(a, int):
                if a == 1:
                    return
                if center:
                    b = child(b, left ^ 1)
                if max(numbers(b)) > a-int(t == 0):
                    raise ValueError(("bad rank step", t, a))
                return
            for right in (0, 1):
                prove(a[right], child(b, left ^ (center | right)), center, right)

        for c in (0, 1):
            prove(child(tree, c), trees[(t+1) % 8], int(t != 7), c)
    return sum(1 for tree in trees for _ in numbers(tree))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--generate", action="store_true", help="rediscover all certificates")
    cli.add_argument("--lean", action="store_true", help="emit the tree definitions")
    args = cli.parse_args()
    trees = stored()
    if args.generate and generate() != trees:
        raise ValueError("generated trees differ from the Lean source")
    size = verify(trees)
    if args.lean:
        print(*definitions(trees), sep="\n")
    else:
        print(f"Verified {size} leaves, at most 65 quiet rounds.")
