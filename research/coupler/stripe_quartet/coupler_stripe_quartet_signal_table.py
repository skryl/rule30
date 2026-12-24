"""Candidate finite ranks for decoding one actual target by two half-periods.

Each snapshot pair consists of six sites followed by the same six sites
one half-period later. Exchange the two snapshots at every transition.
The exchange cancels over an even number of steps.
"""

from collections import defaultdict
from functools import lru_cache

from research.coupler.stripe_quartet.coupler_stripe_quartet_carry_table import six


def turn(s, q):
    a, b = divmod(s, 64)
    return 64*six(b, 1-q)+six(a, q)


def swap(s):
    return 64*(s % 64)+s//64


def obs(s):
    return (s >> 11)*2+(s >> 5 & 1)


def components(graph):
    """Number strongly connected components in topological order."""
    reverse = defaultdict(list)
    for v in graph:
        for u in graph[v]:
            reverse[u].append(v)
    seen, order, comp = set(), [], {}

    def dfs(v):
        seen.add(v)
        for u in graph[v]:
            if u not in seen:
                dfs(u)
        order.append(v)

    def grow(v, i):
        comp[v] = i
        for u in reverse[v]:
            if u not in comp:
                grow(u, i)

    for v in graph:
        if v not in seen:
            dfs(v)
    index = 0
    for v in reversed(order):
        if v not in comp:
            grow(v, index)
            index += 1
    return comp


@lru_cache(maxsize=1)
def certificate():
    steps = [[turn(s, q) for q in (0, 1)] for s in range(4096)]
    active, codes = set(range(4096)), {}
    for depth in range(9):
        successors = {i for s in active for i in steps[s]}
        for t in active-successors:
            codes[t] = 178-depth
        if successors == active:
            break
        active = successors
    if len(active) != 279 or successors != active:
        raise AssertionError("unexpected reachable set")
    states = sorted(active, key=lambda s: (obs(s), s))
    # Merge states with identical future observations for both choices.
    # Distinguish the orientations when a class coincides with its mirror.
    labels = {s: obs(s) for s in states}
    for depth in range(7):
        groups = {}

        def identify(s):
            key = (obs(s), labels[steps[s][0]], labels[steps[s][1]], labels[swap(s)])
            if depth >= 5 and labels[s] == labels[swap(s)]:
                key += (int(s < swap(s))-int(s > swap(s)),)
            return groups.setdefault(key, len(groups))

        labels = {s: identify(s) for s in states}
    if len(groups) != 171:
        raise AssertionError("unexpected number of classes")
    codes.update(labels)
    edges = [None]*len(groups)
    for s in states:
        i = codes[s]
        edge = codes[steps[s][0]], codes[steps[s][1]], codes[swap(s)], obs(s)
        if edge[0] == edge[1] or edges[i] not in (None, edge):
            raise AssertionError(("ambiguous edge", i))
        edges[i] = edge
    graph = {}
    for i, (x, y, _, u) in enumerate(edges):
        for j, (a, b, _, v) in enumerate(edges):
            if u ^ v in (0, 3):
                graph[i, j] = [(k, l) for k in (x, y) for l in (a, b)
                               if edges[k][3] ^ edges[l][3] == u ^ v]
    comp = components(graph)
    levels = [0]*(1+max(comp.values()))
    for v in sorted(comp, key=comp.__getitem__):
        i = comp[v]
        for u in graph[v]:
            j = comp[u]
            if i != j:
                levels[j] = max(levels[j], levels[i]+1)

    def mirror(v):
        return edges[v[0]][2], edges[v[1]][2]

    scores = {v: 2*levels[comp[v]]+int(comp[v] < comp[mirror(v)]) for v in graph}
    for v in graph:
        if v[0] != v[1] and scores[v] == scores[mirror(v)]:
            raise AssertionError(("collision", v))
        if scores[v] >= 64 or any(scores[v] > scores[u] for u in graph[v]):
            raise AssertionError(("invalid potential", v))
    return codes, edges, scores


def lean():
    codes, edges, scores = certificate()
    labels = sum(codes[k] << (8*k) for k in range(4096))
    links = sum((x + (y << 8) + (r << 16) + (u << 24)) << (26*i)
                for i, (x, y, r, u) in enumerate(edges))
    print("import Rule30.CouplerStripeQuartetSignalModel")
    print()
    print("/-! Candidate orbit codes and monotone ranks for the single-output test. -/")
    print("namespace Rule30.WriteChain.Quartet.Signal")
    print()
    print("def cert : Data where")
    print(f"  codes := {labels:#x}")
    print(f"  edges := {links:#x}")
    print("  ranks")
    for k in range(9):
        chunk = sum(scores.get((19*k+i, j), 0) << (1026*i+6*j)
                    for i in range(19) for j in range(171))
        print(f"    | {k} => {chunk:#x}")
    print("    | _ => 0")
    print()
    print("end Rule30.WriteChain.Quartet.Signal")


if __name__ == "__main__":
    lean()
