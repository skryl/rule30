"""Build a finite certificate for reverse Q windows in a Rule 30 field.

This extends the full-cycle calculation in field_lift. Each directed
edge is a length-22 window, in chronological order. We retain endpoints
of finite paths, rather than assuming that every path is cyclic.
The two endpoint ranks count steps from opposite sides.
"""
from argparse import ArgumentParser
from collections import defaultdict
from dataclasses import dataclass
from functools import cache
from pathlib import Path
import re

from research.bobbin.relay.bobbin_relay_rail_twenty_three_field_lift import (
    Q, advance, closure, key, masks, packed, predecessors, raw_edges, reachable,
)

K = 22
LEFT = 34
RIGHT = 12


def limits(edges):
    """Maximum path length forward from a vertex, omitting unbounded vertices."""
    nodes = {q[1:] for q in edges} | {q[:-1] for q in edges}
    rank = {}
    while nodes:
        sinks = nodes - {q[:-1] for q in edges if q[1:] in nodes}
        if not sinks:
            break
        for v in sinks:
            rank[v] = max((1 + rank[q[1:]] for q in edges if q[:-1] == v), default=0)
        nodes -= sinks
    return rank


def ranks(edges, back):
    """Record the incoming and outgoing path length, each clipped separately."""
    left = {w[::-1]: v for w, v in limits({q[::-1] for q in edges}).items()}
    right = limits(edges)
    vertices = {q[1:] for q in edges} | {q[:-1] for q in edges}
    ls = {x: min(LEFT, left.get(x, LEFT)) for x in vertices}
    rs = {x: min(RIGHT, right.get(x, RIGHT)) for x in vertices}
    for q in edges:
        u, v = q[:-1], q[1:]
        assert ls[v] >= min(LEFT, ls[u]+1)
        assert rs[u] >= min(RIGHT, rs[v]+1)
        assert ls[u] < LEFT or rs[v] < RIGHT or q in back
    return {packed(x): ls[x] + 64*rs[x] for x in vertices}


def bans(live, rejected):
    """Find short absent factors. Close them under every predecessor choice."""
    allowed = {K: live}

    @cache
    def shortest(q):
        if not q:
            return ""
        n = len(q)
        if n not in allowed:
            allowed[n] = reachable(n)
        if masks(q) in allowed[n]:
            return ""
        return min(filter(bool, [shortest(q[1:]), shortest(q[:-1]), q]), key=lambda s: (len(s), s))

    needed = {shortest(q) for q in rejected}
    blocked = set()
    while needed:
        q = needed.pop()
        assert q
        blocked.add(q)
        for z in "012":
            for r in predecessors(q+z):
                f = shortest(r)
                if f not in blocked:
                    needed.add(f)
                rejected.add(r)
    witness = {}
    for r in rejected:
        f = shortest(r)
        assert f in blocked
        j = len(r)-r.index(f)-len(f)
        witness[key(r)] = 32*j + len(f)
    shortest.cache_clear()
    return {key(q) for q in blocked}, witness


def certificate():
    live, edges, back, front, radius = closure(K, finite=True)
    assert radius == LEFT
    rank = ranks(edges, back)
    blocked, witness = bans(live, set(raw_edges(back))-edges)
    for i in range(12):
        assert (Q*3)[i:i+K] in back & front
    for q in front:
        assert q[0] == q[12]
        for b in (0, 1):
            assert advance(q, b) not in back-front
    return blocked, witness, {packed(q) for q in back}, rank, {packed(q) for q in front}


def encode(values, width):
    """Pack little-endian integer slots. No reliance on host byte order."""
    out = 0
    for v in reversed(values):
        assert 0 <= v < 1 << width
        out = (out << width) | v
    return out


@dataclass(frozen=True)
class Hint:
    bins: int
    size: int
    offsets: int
    values: int

    def get(self, x):
        offset = (self.offsets >> (16*(x % self.bins))) & 65535
        return (self.values >> (12*((x//self.bins + offset) % self.size))) & 4095

    def lean(self):
        return f"⟨{self.bins}, {self.size}, 0x{self.offsets:x}, 0x{self.values:x}⟩"


def hints(values):
    """Bucket displacement for cheap lookup in the Lean kernel.

    A bad hint can make the checker reject. Every membership lookup
    still compares the supplied key, and all inequalities are checked.
    """
    bins = len(values)//3+1
    buckets = defaultdict(list)
    for x in sorted(values):
        buckets[x % bins].append(x)
    order = sorted(buckets, key=lambda i: (-len(buckets[i]), i))
    for size in range(len(values)*6//5+1, 65536):
        offsets = [0]*bins
        slots = [None]*size
        for i in order:
            base = [x//bins % size for x in buckets[i]]
            if len(base) != len(set(base)):
                break
            for d in range(min(8000, size)):
                if all(slots[(v+d) % size] is None for v in base):
                    offsets[i] = d
                    for x, v in zip(buckets[i], base):
                        slots[(v+d) % size] = values[x]
                    break
            else:
                break
        else:
            h = Hint(bins, size, encode(offsets, 16), encode([x or 0 for x in slots], 12))
            assert all(h.get(k) == v for k, v in values.items())
            return h
    raise ValueError("no displacement table found")


def member(keys):
    ks = sorted(keys)
    assert 0 < len(ks) < 4096
    h = hints({k: i for i, k in enumerate(ks)})
    return f"⟨{len(ks)}, 0x{encode(ks, 40):x},\n    {h.lean()}⟩"


def tables(data):
    blocked, witness, back, rank, front = data
    return (member(blocked), hints(witness).lean(), member(back), hints(rank).lean(), member(front))


FIELDS = ("blocked", "witness", "back", "rank", "front")
SOURCE = Path(__file__).resolve().parents[3] / "Rule30" / "ComplexityWindowData.lean"


def verify(source=SOURCE):
    """Compare a deterministic reconstruction with all five literal tables."""
    data = certificate()
    actual = re.findall(r"^def (\w+) : (?:Hint|Keys) :=\s+(⟨.*?⟩⟩?)$",
                        source.read_text(), re.MULTILINE | re.DOTALL)
    expected = list(zip(FIELDS, tables(data)))
    if actual != expected:
        raise ValueError("finite window certificate mismatch")
    return dict(zip(FIELDS, map(len, data)))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true", help="print the five literal tables")
    args = parser.parse_args()
    if args.emit:
        for name, table in zip(FIELDS, tables(certificate())):
            ty = "Hint" if name in ("witness", "rank") else "Keys"
            print(f"def {name} : {ty} :=\n  {table}\n")
        return
    for name, size in verify().items():
        print(f"{name:8}  {size}")
    print(f"finite bound  {1+LEFT+RIGHT} * width + {K} ticks")


if __name__ == "__main__":
    main()
