"""Finite exclusion of 579 consecutive silent rounds on B75 Pulse.

Each window starts at site 1, low bit first. Each eight-tick edge
admits a fresh unconstrained bit to the east at every tick. No call
depends on a particular eastern half-line or a source interpreter.
"""

from dataclasses import dataclass

from research.forward_loom.b75_pulse.forward_loom_b75_pulse import VALID


@dataclass(frozen=True)
class Level:
    width: int
    candidates: int
    edges: int
    left: int
    right: int
    survivors: int


def successors(x, width):
    """All round successors modulo the width, with free right inputs."""
    hi = 1 << (width - 1)
    mask = 2*hi - 1
    active = {x}
    for k in range(8):
        # The eastern bit matters precisely when the old top bit is low.
        nxt = set()
        for y in active:
            z = ((2*y + (k != 7)) ^ (y | (y >> 1))) & mask
            nxt.add(z)
            if y < hi:
                nxt.add(z ^ hi)
        active = nxt
    return active


def _trim(incoming, outgoing):
    """Discard sources in parallel layers until none remain."""
    layer = {x for x, edges in incoming.items() if not edges}
    removed = 0
    while layer:
        fresh = set()
        for x in layer:
            for y in outgoing[x]:
                incoming[y].remove(x)
                if not incoming[y]:
                    fresh.add(y)
            del incoming[x], outgoing[x]
        removed += 1
        layer = fresh
    return removed


def check(width, candidates):
    """Return the deletion counts and the surviving induced graph."""
    out = {x: successors(x, width) & candidates for x in candidates}
    edges = sum(map(len, out.values()))
    inc = {x: set() for x in candidates}
    for x, targets in out.items():
        for y in targets:
            inc[y].add(x)
    left = _trim(inc, out)
    right = _trim(out, inc)
    return Level(width, len(candidates), edges, left, right, len(out)), set(out)


def certificate(max_width=56):
    """Rebuild each level from its predecessor. No stored graph is used."""
    candidates = set(VALID) - {19}
    for width in range(5, max_width + 1):
        level, retained = check(width, candidates)
        yield level
        if not retained:
            break
        candidates = retained | {x + (1 << width) for x in retained}


def bound(levels):
    """One retained central position, plus all discarded ends."""
    levels = list(levels)
    if not levels or levels[-1].survivors:
        raise ValueError("no exclusion proved at these widths")
    return 1 + sum(l.left + l.right for l in levels)


def main():
    levels = list(certificate())
    print("width candidates edges left right survivors")
    for row in levels:
        print(row.width, row.candidates, row.edges, row.left, row.right, row.survivors)
    n = bound(levels)
    print(f"Every interval of {n} consecutive aligned rounds has a packet.")
    print("Lean plan", [(l.left, l.right) for l in levels])


if __name__ == "__main__":
    main()
