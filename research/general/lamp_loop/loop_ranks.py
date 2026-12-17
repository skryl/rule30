"""Reconstruct the three short-instruction recurrence certificates."""
import argparse
import re
from research import REPO_ROOT
from research.general.lamp_nand.lamp_nand import (
    child, children, collapse, definitions, evolve, graph, numbers, parse, shrink, step,
)
from research.quick_library.steer_standby_tap_bound.quick_library_steer_standby_tap_bound import ceiling


def trigger(kind, x):
    """The word starts a short instruction with the indicated property."""
    if x & 1 == 0 or x & 31 == 19:
        return False
    if kind < 2:
        return (evolve(0, x) >> 4) & 1 == kind
    for t in range(8):
        x = evolve(t, x)
    return x & 31 != 19


def allowed(kind):
    """Project the quiet set to successively wider initial prefixes."""
    width = 6 if kind < 2 else 13
    ok = [x for x in range(1 << width) if x & 7 in (0, 3, 7) and not trigger(kind, x)]
    return [{x % (1 << k) for x in ok} for k in range(width+1)]


def trim(kind):
    """Remove transient vertices, extending unresolved prefixes by one bit."""
    intervals = allowed(kind)
    words = []
    end = []
    live = [set(range(8)) for _ in range(8)]
    for k in range(3, 36):
        if k > 3:
            live = [s | {x | (1 << (k-1)) for x in s} for s in live]
        if k < len(intervals):
            end.extend((0, k, x) for x in live[0]-intervals[k])
            live[0].intersection_update(intervals[k])
        active = {(t, x) for t in range(8) for x in live[t]}
        out = {s: set() for s in active}
        inc = {s: set() for s in active}
        for t, x in active:
            for b in (0, 1):
                y = step(t, x | (b << k), k)
                q = (t+1) % 8, y
                if q in active:
                    out[t, x].add(q)
                    inc[q].add((t, x))
        while True:
            remove = {q for q in active if not out[q] or not inc[q]}
            if not remove:
                break
            for q in remove:
                for s in out[q]:
                    inc[s].discard(q)
                for s in inc[q]:
                    out[s].discard(q)
            words.extend((t, k, x) for t, x in remove)
            active -= remove
        if not active:
            return words, end
        live = [set() for _ in range(8)]
        for t, x in active:
            live[t].add(x)
    raise ValueError("unresolved recurrent component")


def generate(kind):
    words, end = trim(kind)
    ticks = ceiling(graph(words))
    levels = {v: 2*((ticks[v]+7)//8)+int(v[0] == 0) for v in words}
    levels.update((v, 1) for v in end)

    def node(v):
        return levels[v] if v in levels else tuple(node(c) for c in children(v))

    trees = collapse([node((t, 0, 0)) for t in range(8)])
    while True:
        old = trees[:]
        for t in range(8):
            shrink(0, trees, t)
        if old == trees:
            return trees


def verify(kind, trees):
    """Validate parity, initial eligibility and every compatible edge."""
    if len(trees) != 8:
        raise ValueError("phase count")
    limit = max(numbers(trees[0]))//2
    quiet = allowed(kind)
    for x in quiet[-1]:
        tree = trees[0]
        for i in range(len(quiet)-1):
            tree = child(tree, x >> i & 1)
        if any(n % 2 == 0 or n < 3 for n in numbers(tree)):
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
    if limit != (36, 32, 25)[kind]:
        raise ValueError("rank bound")
    return limit


def stored(kind):
    text = (REPO_ROOT / "Rule30" / "LampLoopRanks.lean").read_text()
    name = ("Off", "On", "Again")[kind]
    part = text.split(f"namespace {name}\n", 1)[1].split(f"end {name}\n", 1)[0]
    data = dict(re.findall(r"^def r([0-7]) : Tree := (.*)$", part, re.MULTILINE))
    return [parse(data[str(i)]) for i in range(8)]


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--generate", action="store_true", help="rediscover all certificates")
    cli.add_argument("--lean", action="store_true", help="emit the tree definitions")
    args = cli.parse_args()
    for kind, name in enumerate(("Off", "On", "Again")):
        trees = stored(kind)
        if args.generate and generate(kind) != trees:
            raise ValueError("generated trees differ from the Lean source")
        limit = verify(kind, trees)
        if args.lean:
            print(f"namespace {name}", *definitions(trees), f"end {name}", sep="\n")
        else:
            size = sum(1 for tree in trees for _ in numbers(tree))
            print(f"{name} verified {size} leaves, at most {limit} quiet rounds.")


if __name__ == "__main__":
    main()
