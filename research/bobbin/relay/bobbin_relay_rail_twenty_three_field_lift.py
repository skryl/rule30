"""Reconstruct and cross-check the Rule 30 whole-period return certificate.

The words here run in ordinary chronological order. Lean reads a right ray
in inverse time, making the first digit below the least significant one.
The Lean kernel checks the supplied tables independently of this search.
"""
from argparse import ArgumentParser
from collections import defaultdict
from functools import lru_cache
from itertools import product
from pathlib import Path
import re

Q = "200212201220"
INCOMING = {"00": "0", "01": "0", "02": "1", "12": "2", "20": "2",
            "21": "12", "22": "0"}
SOURCE = (Path(__file__).resolve().parents[3] / "Rule30"
          / "BobbinRelayRailTwentyThreeParallelFieldLiftData.lean")


def advance(s: str, b: int) -> str:
    """One spatial step, with a supplied rightmost boundary bit."""
    out = []
    for q in reversed(s):
        b ^= q != "0"
        out.append("2" if b else "1" if q == "2" else "0")
    return "".join(reversed(out))


def predecessors(s: str):
    """All rays locally permitted before the word with a one-tick extension."""
    choices = [INCOMING.get(x+y, "") for x, y in zip(s, s[1:])]
    return map("".join, product(*choices))


def raw_edges(states):
    for q in states:
        for z in "012":
            if q[1:]+z in states:
                yield from predecessors(q+z)


def masks(q: str) -> int:
    live = sum((c != "0") << i for i, c in enumerate(q))
    hot = sum((c == "2") << i for i, c in enumerate(q))
    return live | (hot << len(q))


def reachable(k: int) -> set[int]:
    """Search k-tick factors. One spatial step is a parallel prefix XOR."""
    mask = (1 << k)-1
    todo, seen = [0], {0}
    for w in todo:
        live, hot = w & mask, w >> k
        nxt = live << 1
        delta = 1
        while delta < k:
            nxt ^= nxt << delta
            delta *= 2
        nxt &= mask
        for b in (nxt, nxt ^ mask):
            v = (b | hot) | (b << k)
            if v not in seen:
                todo.append(v)
                seen.add(v)
    return seen


def components(edges: set[str]) -> dict[str, int]:
    """Assign strongly connected components in a topological order."""
    graph, rev = defaultdict(list), defaultdict(list)
    for q in sorted(edges):
        graph[q[:-1]].append(q[1:])
        rev[q[1:]].append(q[:-1])
    post, seen, rank = [], set(), {}
    for root in sorted(set(graph) | set(rev)):
        pending = [(root, False)]
        while pending:
            u, leave = pending.pop()
            if leave:
                post.append(u)
            elif u not in seen:
                seen.add(u)
                pending.append((u, True))
                pending.extend((v, False) for v in graph[u])
    for j, root in enumerate(reversed(post)):
        pending = [root]
        while pending:
            u = pending.pop()
            if u not in rank:
                rank[u] = j
                pending.extend(rev[u])
    return rank


def cycles(edges):
    rank = components(edges)
    return {r for r in edges if rank[r[:-1]] == rank[r[1:]]}


def trim(edges):
    """Only finite boundary loss, used by the optional stronger calculation."""
    removed = 0
    while True:
        sources = {r[:-1] for r in edges}
        destinations = {r[1:] for r in edges}
        good = {r for r in edges if r[1:] in sources and r[:-1] in destinations}
        if len(good) == len(edges):
            return good, removed
        removed += 1
        edges = good


def closure(k: int, *, finite=False):
    live = reachable(k)
    pulse = Q * (1+(k+10)//12)
    initial = {pulse[j:j+k] for j in range(12)}
    assert all(len(q) == k for q in initial)
    back = initial.copy()

    @lru_cache(None)
    def via(q):
        return {r for r in predecessors(q) if masks(r) in live}

    while True:
        edges = set()
        for q in back:
            for z in "012":
                if q[1:]+z in back:
                    edges.update(via(q+z))
        if finite:
            good, radius = trim(edges)
        else:
            good, radius = cycles(edges), None
        if good <= back:
            break
        back |= good
    front = initial.copy()
    while True:
        later = {advance(r, b) for r in front for b in (0, 1)} & back
        if later <= front:
            break
        front |= later
    assert all(s[12:] == s[:-12] for s in front)
    return live, edges, back, front, radius


def packed(q: str) -> int:
    return int(q[::-1], 3)


def key(q: str) -> int:
    return 32*packed(q)+len(q)


def reconstruct():
    k = 16
    live, edges, back, front, _ = closure(k)
    # Every bad window comes with a short forbidden substring. Close the
    # forbidden list under all allowed predecessor choices.
    by_size = [set() for _ in range(k+1)]
    for w in live:
        a, b = w % (1 << k), w >> k
        for j in range(2, k+1):
            by_size[j].add((a % (1 << j)) | ((b % (1 << j)) << j))

    @lru_cache(None)
    def forbidden(q):
        for n in range(2, len(q)+1):
            hits = [q[j:j+n] for j in range(len(q)+1-n)
                    if masks(q[j:j+n]) not in by_size[n]]
            if hits:
                return min(hits)
        raise ValueError(f"expected a forbidden subword of {q}")

    rejected = set(raw_edges(back)) - edges
    pending = {forbidden(r) for r in rejected}
    blocked = set()
    while pending:
        q = pending.pop()
        blocked.add(q)
        for z in "012":
            for r in predecessors(q+z):
                rejected.add(r)
                f = forbidden(r)
                if f not in blocked:
                    pending.add(f)

    def witness(q):
        f = forbidden(q)
        return 32*(len(q)-q.index(f)-len(f))+len(f)

    return {
        "blocked": {key(q): 0 for q in blocked},
        "witness": {key(r): witness(r) for r in rejected},
        "back": {packed(q): 0 for q in back},
        "rank": {packed(q): r for q, r in components(edges).items()},
        "front": {packed(q): 0 for q in front},
    }, edges


def read_tables(source=SOURCE):
    text = source.read_text()
    for name, length, digits in re.findall(
            r"def (\w+) : Table :=\s+⟨(\d+),0x([a-f0-9]+)⟩", text):
        value, rows = int(digits, 16), {}
        for _ in range(int(length)):
            value, code = divmod(value, 1 << 44)
            index, payload = divmod(code, 1 << 12)
            rows[index] = payload
        assert not value and len(rows) == int(length)
        yield name, rows


def verify():
    generated, edges = reconstruct()
    actual = dict(read_tables())
    assert actual.keys() == generated.keys()
    for field in generated:
        if field != "rank":
            assert actual[field] == generated[field], field
    # Rankings need only be monotone. Independent component orders can vary.
    assert actual["rank"].keys() == generated["rank"].keys()
    for q in edges:
        a, b = packed(q[:-1]), packed(q[1:])
        for table in (actual, generated):
            left, right = table["rank"][a], table["rank"][b]
            assert left <= right
            assert (left == right) == (packed(q) in actual["back"])
    return {name: len(rows) for name, rows in actual.items()}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--finite", action="store_true")
    args = parser.parse_args()
    for name, size in verify().items():
        print(f"{name:8}  {size}")
    if args.finite:
        _, edges, back, front, r = closure(22, finite=True)
        print(f"finite calculation  {len(edges)} candidates  {len(back)} backward"
              f"  {len(front)} forward  trim radius {r}")
        print(f"calculated bound  {2*r+1} * width + 24 ticks")


if __name__ == "__main__":
    main()
