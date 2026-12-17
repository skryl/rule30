"""Test short autonomous Bobbin routes by resolving both sides of a crossing.

The directed graph joins prior balanced prefixes to their eventual
exit phases. Any live terminal would require a path from its own
right rotation. This replay builds the graph independently of the
three-color certificate used by Lean.
"""
from collections import defaultdict
from itertools import product
from typing import NamedTuple

from research.forward_loom_bobbin.clone.forward_loom_bobbin_clone import alphabet, trace
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


def retreat(s, w):
    """Recover the inputs of each sweep from its outputs and an unmatched suffix."""
    phases = []
    for q in s:
        p = (q-w.count(3)) % 5
        actual, w = send(p, w)
        if actual != q:
            raise AssertionError("incorrect inverse phase")
        phases.append(p)
    return tuple(phases), w


def pivots(k):
    """Each self-crossing is a split of a single letter's output."""
    for p in product(range(5), repeat=k):
        for r in range(5):
            q, word = drive(p, (r,))
            for j, c in enumerate(word):
                if r == c:
                    yield p, word[:j], q, word[j+1:]


class Prior(NamedTuple):
    reason: str
    phases: tuple[int, ...]
    generations: int


def resolve(p, x):
    """Peel backwards until a balanced prefix, closed alphabet or exact cycle."""
    seen = set()
    while x:
        if (p, x) in seen:
            return Prior("cycle", p, len(seen))
        if alphabet(p).issuperset(x):
            return Prior("closed", p, len(seen))
        seen.add((p, x))
        p, x = retreat(p, x)
    return Prior("balanced", p, len(seen))


def reach(edges, q):
    touched = set()
    todo = [q]
    while todo:
        p = todo.pop()
        if p in touched:
            continue
        touched.add(p)
        todo.extend(edges[p])
    return touched


class Survey(NamedTuple):
    crossings: int
    closed: int
    cycles: int
    edges: int
    live: int
    ancestors: int
    longest: int


def survey(k):
    if not 1 <= k <= 4:
        raise ValueError("expected one to four phases")
    pred = defaultdict(set)
    live = set()
    lengths = []
    crossings = closed = cycles = 0
    for p, x, q, y in pivots(k):
        crossings += 1
        final = trace(q, y)
        if final.word:
            live.add(final.phases)
        prior = resolve(p, x)
        if prior.reason == "balanced":
            pred[final.phases].add(prior.phases)
        elif prior.reason == "closed":
            closed += 1
        else:
            cycles += 1
        lengths.append((final.phases, prior.generations))
    monitored = set()
    for q in live:
        sources = reach(pred, q)
        if q[-1:]+q[:-1] in sources:
            raise AssertionError(f"possible autonomous growth at {q}")
        monitored.update(sources)
    longest = max((n for q, n in lengths if q in monitored), default=0)
    return Survey(crossings, closed, cycles, sum(map(len, pred.values())),
                  len(live), len(monitored), longest)


if __name__ == "__main__":
    for length in range(1, 5):
        print(length, survey(length))
