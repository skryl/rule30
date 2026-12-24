"""Finite observations of a rightmost high from bounded pieces of a moving pair.

The small guard length is experimental. The all-age theorem uses the
much larger mathematical bound East.through, which is never expanded here.
"""

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_wake import (
    dimensions, periodic,
)
from research.general.orbits.orbits import sample


def address(g, d, initial, epoch):
    if min(initial, epoch) < 0:
        raise ValueError("negative input or epoch")
    width = dimensions(g, d)[0]
    return 12186+2932*max(0, d*initial-500)+width*epoch


def location(g, d, initial, proposed, guard, tick):
    """One prescribed path. Absolute tick zero here is the first discharge."""
    _, duration, speed = dimensions(g, d)
    start = address(g, d, initial, proposed) + 15*d*initial + guard
    return start - speed*tick//duration


def recover(bits, moves):
    """Reversed initial segment. A 1 in moves means a step west."""
    if not bits or len(moves)+1 != len(bits) or any(b not in (0, 1) for b in moves):
        raise ValueError("one west-or-stay move between each two consecutive samples")
    if any(p not in ("00", "01", "10", "11") for p in bits):
        raise ValueError("expected pairs of raw bits")
    x, y = (int("".join(pair[j] for pair in reversed(bits)), 2) for j in range(2))
    west = sum(v << t for t, v in enumerate(moves))
    result = []
    for _ in bits:
        result.append(str(x & 1))
        aligned = ((x >> 1) & ~west) | ((y >> 1) & west)
        x, y = aligned ^ (x | y), x
    return "".join(result)


def replay(backend="auto"):
    g, d, initial = 5, 1, 0
    guard, last = 256, 3
    w, duration, speed = dimensions(g, d)
    candidates = range(last+1)
    z = [address(g, d, initial, j) for j in candidates]
    row = periodic(g, ((3, 1),), d*initial)
    # 010 witnesses, proved separately in East.phase for all fifteen phases.
    keys = [36, 2, 6, 0, 12, 1, 8, 1, 6, 8, 1, 14, 9, 10, 5]
    markers = [(t, 407-2*w-t-k-2, 3) for t, k in enumerate(keys)]
    queries = set(markers)
    strips, paths = {}, {}
    for j in candidates:
        strips[j] = duration*j, z[0]-speed*j, z[-1]-z[0]+guard+1
        queries.add(strips[j])
        for n in candidates:
            times = range(duration*j, duration*j+guard+1)
            path = [(t, location(g, d, initial, n, guard, t), 2) for t in times]
            queries.update(path)
            paths[j, n] = path
    queries = sorted(queries)
    engine, data = sample(row, queries, backend)
    raw = dict(zip(queries, data))
    if any(raw[p] != "010" for p in markers):
        raise RuntimeError("wrong synchronizing word")
    hits = []
    for j in candidates:
        strip = raw[strips[j]]
        if strip.rfind("1")+z[0] != z[j]:
            raise RuntimeError("unexpected rightmost bit")
        for n in candidates:
            path = paths[j, n]
            moves = [p[1]-q[1] for p, q in zip(path, path[1:])]
            observed = recover([raw[p] for p in path], moves)
            at = z[n]-z[0]
            if observed[::-1] != strip[at:at+guard+1]:
                raise RuntimeError("moving inverse disagrees with spatial record")
            if observed == "0"*guard+"1":
                hits.append((j, n))
    if hits != [(n, n) for n in candidates]:
        raise RuntimeError("experimental guard failed a finite comparison")
    return engine, len(queries), queries[-1][0], guard, hits


if __name__ == "__main__":
    print(replay(), flush=True)
