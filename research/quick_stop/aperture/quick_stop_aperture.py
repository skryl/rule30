"""Classify long quiet intervals of the QuickStop clock on sites 1 through 23.

Every graph allows both possible eastern neighbours whenever they preserve
the known interval. At each width, remove vertices that cannot be reached
from the past or continued into the future. Each round of removals costs
one tick at each end of the guaranteed interval.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.quick_stop.overview.quick_stop import pack, tick
from research.quick_stop.free.quick_stop_free import HITS

CLOCK = 0x7C3
OUT = 8191
BLOCKS = ((11, 15), (16, 18), (19, 20), (21, 25), (26, 29), (30, 31), (32, 33))


def update(w, phase, z, bit):
    c = CLOCK >> phase & 1
    return (phase+1) % 11, tick(z + (bit << w), c) % (1 << w)


def entrance():
    current = {14 + 64*j for j in range(32) if j not in HITS}
    states = set()
    for phase in range(11):
        states.update((phase, z) for z in current)
        current = {update(11, phase, z, bit)[1] for z in current for bit in (0, 1)}
    return states


def prune(w, states):
    """Return survivors and ordered layers of starting and ending ranks."""
    incoming = {x: set() for x in states}
    outgoing = {x: set() for x in states}
    for x in states:
        for bit in (0, 1):
            y = update(w, *x, bit)
            if y in states:
                incoming[y].add(x)
                outgoing[x].add(y)
    ranks = []
    while True:
        lost = {x: not outgoing[x] for x in states if not incoming[x] or not outgoing[x]}
        if not lost:
            return states, ranks
        ranks.append(lost)
        for x in lost:
            for y in incoming[x]:
                outgoing[y].discard(x)
            for y in outgoing[x]:
                incoming[y].discard(x)
        states -= lost.keys()


@dataclass
class Graph:
    width: int
    labels: dict
    edges: list
    depth: int
    codes: list

    def data(self):
        return pack(64, (z + (phase << 33) + (a << 37) + (b << 50)
                         for (phase, z), (a, b) in zip(self.labels, self.edges)))


def graphs():
    old = {}
    for w in range(11, 34):
        if w == 11:
            states, ranks = entrance(), []
        else:
            pairs = [(phase, z + (b << (w-1))) for phase, z in old for b in (0, 1)]
            states, ranks = prune(w, set(pairs))
        labels = {x: i for i, x in enumerate(sorted(states))}
        assert len(labels) < OUT
        edges = [tuple(labels.get(update(w, *x, b), OUT) for b in (0, 1)) for x in labels]
        codes = labels.copy()
        size = len(labels)
        for i, group in enumerate(ranks):
            for x, ending in group.items():
                codes[x] = size+i+ending*len(ranks)
        instructions = [codes[x] for x in pairs] if old else []
        yield Graph(w, labels, edges, len(ranks), instructions)
        old = labels


def tables(all_graphs, block):
    """Emit declarations and kernel checks for one block of widths."""
    first, last = BLOCKS[block]
    for w in range(first, last+1):
        g = all_graphs[w]
        print(f"def graph{w} : Graph := ⟨{w},{len(g.labels)},0x{g.data():x}⟩")
        if w == 11:
            lookup = pack(9, (g.labels.get((0, 14+64*i), 0) for i in range(32)))
            print(f"def start (i : Nat) := (0x{lookup:x} >>> (9*i))%512")
        else:
            print(f"def lift{w} : Lift := ⟨{g.depth},0x{pack(14,g.codes):x}⟩")
            print("set_option maxHeartbeats 4000000 in")
            print(f"theorem check{w} : Checks graph{w-1} graph{w} lift{w} := by decide +kernel")
        print()

VISIBLE = 23
SPLIT = 9


def classify(g):
    """Split the only branching symbol by whether 0 can follow next."""
    raw = [z % (1 << VISIBLE) for _, z in g.labels]
    words = sorted({raw[i] for x, i in g.labels.items() if x[0] == 0})
    assert len(words) == 11 and words[SPLIT] == 0x7A5A8E
    phases = [set() for _ in range(11)]
    for (phase, z), i in g.labels.items():
        phases[phase].add(i)

    def close(heads):
        result = [set() for _ in g.labels]
        for i in phases[0]:
            result[i] = {heads[i]}
        for t in range(10, 0, -1):
            for i in phases[t]:
                result[i] = set().union(*(result[j] for j in g.edges[i] if j != OUT))
        return result

    symbols = [words.index(raw[i]) if i in phases[0] else 0 for i in range(len(raw))]
    first = close(symbols)
    for i in phases[0]:
        if symbols[i] == SPLIT and any(0 in first[j] for j in g.edges[i] if j != OUT):
            symbols[i] = 11
    mask = close(symbols)
    adj = [set() for _ in range(12)]
    for i in phases[0]:
        for j in g.edges[i]:
            if j != OUT:
                adj[symbols[i]].update(mask[j])
    for i, pair in enumerate(g.edges):
        allow = adj[symbols[i]] if i in phases[0] else mask[i]
        assert all(j == OUT or mask[j] <= allow for j in pair)
    return words, symbols, mask, adj


def simple(i):
    return SPLIT if i == 11 else i


def histories(adj):
    """Project the split label back to the actual visible cells."""
    arcs = {(simple(a), simple(b)) for a in range(12) for b in adj[a]}
    assert all((simple(a), simple(b), simple(c)) != (9, 9, 0)
               for a in range(12) for b in adj[a] for c in adj[b])
    levels = [[0]]
    lookups = []
    for n in range(7):
        values = []
        route = []
        for z in levels[-1]:
            for c in range(11):
                if (n == 0 or (z % 16, c) in arcs) and not (z % 256 == 0x99 and c == 0):
                    route.append(len(values))
                    values.append(16*z+c)
                else:
                    route.append(0)
        levels.append(values)
        lookups.append(route)
    return levels, lookups, arcs


def bitset(s):
    return sum(1 << i for i in s)


def colors(g):
    words, symbols, masks, adj = classify(g)
    levels, lookups, arcs = histories(adj)
    print(f"def words : Nat := 0x{pack(24,words):x}")
    records = (a + (bitset(s) << 4) for a, s in zip(symbols, masks))
    print(f"def codes : Nat := 0x{pack(16,records):x}")
    print(f"def links : Nat := 0x{pack(12,map(bitset,adj)):x}")
    print(f"def arcs : Nat := 0x{bitset(11*a+b for a, b in arcs):x}")
    print()
    print("def book : Nat → Nat × Nat × Nat")
    for n, layer in enumerate(levels):
        targets = pack(7, lookups[n]) if n < 7 else 0
        print(f"  | {n} => ({len(layer)},0x{pack(28,layer):x},0x{targets:x})")
    print("  | _ => (0,0,0)")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--block", type=int, choices=range(len(BLOCKS)))
    parser.add_argument("--colors", action="store_true")
    args = parser.parse_args()
    stages = {g.width: g for g in graphs()}
    if args.block is not None:
        tables(stages, args.block)
    elif args.colors:
        colors(stages[33])
    else:
        print("Total margin", sum(g.depth for g in stages.values()))
        words, _, _, adj = classify(stages[33])
        print("Sites 1–23", *(hex(z) for z in words))
        print("Color graph", *(sorted(s) for s in adj))
        levels, _, _ = histories(adj)
        print("Histories at lengths 0 to 7", *map(len, levels))


if __name__ == "__main__":
    main()
