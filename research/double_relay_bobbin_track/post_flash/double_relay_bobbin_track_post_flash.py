"""A simultaneous four-cell test of armed Flare outputs.

The pruning table is a proof certificate. The detector itself uses
only the current row's four raw bits.
"""

from research.flare.first.flare_first import bit
from research.flare.three.flare_three import build, location

SITES = (-5, -4, -2, 2)


def alarm(a, b, c, d):
    """Inputs in increasing site order."""
    return bool(a ^ b ^ c) if d else bool(a or not c)


def observed(word):
    """A packed window with its least significant bit at site -5."""
    return alarm(*((word >> (i + 5)) & 1 for i in SITES))


def successors(x):
    """Allow arbitrary *new* end cells, a superset of possible steps."""
    for left in (0, 1):
        for right in (0, 1):
            interior = ((x << 1) ^ (x | (x >> 1))) & 254
            yield left + interior + (right << 8)


def certificate():
    """Regenerate PostFlashRank, checking all possible transitions."""
    tags = [0] * 512
    core = {x for x in range(512) if not observed(x)}
    sizes = []
    while True:
        sizes.append(len(core))
        edges = {x: core.intersection(successors(x)) for x in core}
        incoming = set().union(*edges.values())
        keep = {x for x in incoming if edges[x]}
        if keep == core:
            break
        for x in core - keep:
            tags[x] = len(sizes) + 16 * (not edges[x])
        core = keep
    assert len(sizes) == 12 and sizes[-1] == 44
    phases = [sum(bit(33 + 39 * t + i) << i for i in range(8)) for t in range(11)]
    for x in core:
        p = 11 if x % 16 == 10 else phases.index(x % 256)
        tags[x] = 12 + 16 * p
    for x in core:
        p = tags[x] // 16
        assert all(tags[y] // 16 == (11 if p == 11 else (p + 1) % 11) for y in edges[x])
    table = int.from_bytes(bytes(tags), "little")
    west = sum((x % 16) << (4 * p) for p, x in enumerate(phases + [10]))
    return sizes, table, west


def hits(row, ticks, *, flip=None):
    """Exact backwards cone. Optional edit (date, site) precedes observation."""
    if ticks < 0:
        raise ValueError("negative horizon")
    lo = -5 - ticks
    state = int("".join(str(row[i]) for i in range(2 + ticks, lo - 1, -1)), 2)
    events = []
    for t in range(ticks + 1):
        pad = ticks - t
        if flip is not None and t == flip[0] and -5 - pad <= flip[1] <= 2 + pad:
            state ^= 1 << (pad + flip[1] + 5)
        if observed(state >> pad):
            events.append(t)
        state ^= (state >> 1) | (state >> 2)
    return events


def replay(z, tick, depth=3, extra=600):
    """Delayed raw source cell, physical inverters, normal and edited runs."""
    if extra < 0:
        raise ValueError("negative follow-up")
    row = build(z, tick, depth)
    site = location(tick, depth)
    due = tick + 2 * site - depth - 3
    raw = list(row.cone(site, site, tick))[-1][0]
    ordinary = hits(row, due + extra)
    changed = hits(row, due + extra, flip=(tick, site))
    active, silent = (ordinary, changed) if raw ^ (depth % 2) else (changed, ordinary)
    assert not silent and active[0] == due
    for cut in range(due, due + extra + 1):
        limit = cut + (cut - due + 158) // 2
        if limit <= due + extra:
            assert any(cut <= j <= limit for j in active)
    return raw, due, ordinary, changed


if __name__ == "__main__":
    print("survivor counts", certificate()[0])
    for depth in (1, 2, 3, 4):
        raw, due, ordinary, changed = replay(0x27A, 13, depth)
        print("depth", depth, "raw", raw, "due", due, "counts", len(ordinary), len(changed))
