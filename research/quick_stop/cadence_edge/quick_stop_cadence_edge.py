"""The first cell beyond the twenty-column Quick Stop plateau.

Forbid every low at site 21 on successive successful waits and ask which
prefixes survive. The graph reads from the prescribed site 20 clock.
"""
from argparse import ArgumentParser

from research.quick_stop.overview.quick_stop import pack, tick
from research.quick_stop.aperture.quick_stop_aperture import Graph, OUT
from research.quick_stop.free_wave.quick_stop_free_wave import MISS

DRIVE = 0x66F
BLOCKS = ((7, 12), (13, 17), (18, 21), (22, 27))


def advance(width, phase, z, b):
    return (phase+1) % 11, tick(z | b << width, DRIVE >> phase & 1) % (1 << width)


def initial():
    words = {z for z in MISS if z & 1}
    out = set()
    for phase in range(11):
        out.update((phase, z) for z in words)
        words = {advance(7, phase, z, b)[1] for z in words for b in range(2)}
    return out


def prune(width, vertices):
    outgoing = {v: {advance(width, *v, b) for b in range(2)} & vertices for v in vertices}
    incoming = {v: set() for v in vertices}
    for v, row in outgoing.items():
        for w in row:
            incoming[w].add(v)
    ranks = []
    while True:
        lost = {v: not outgoing[v] for v in vertices if not incoming[v] or not outgoing[v]}
        if not lost:
            return vertices, ranks
        ranks.append(lost)
        for v in lost:
            for w in incoming[v]:
                outgoing[w].discard(v)
            for w in outgoing[v]:
                incoming[w].discard(v)
        vertices -= lost.keys()


def graphs():
    last = {}
    pending = []
    for w in range(7, 28):
        if w == 7:
            survivors, ranks = initial(), []
        else:
            pending = [(t, z | (h << (w-1))) for t, z in last for h in range(2)]
            survivors, ranks = prune(w, set(pending))
        labels = {p: i for i, p in enumerate(sorted(survivors))}
        assert len(labels) < OUT
        rows = [tuple(labels.get(advance(w, *x, b), OUT) for b in range(2)) for x in labels]
        codes = labels.copy()
        for k, lost in enumerate(ranks):
            for v, ending in lost.items():
                codes[v] = len(labels)+k+ending*len(ranks)
        yield Graph(w, labels, rows, len(ranks), [codes[p] for p in pending])
        last = labels


def emit(data, block):
    lo, hi = BLOCKS[block]
    for g in data:
        w = g.width
        if not lo <= w <= hi:
            continue
        print(f"def g{w} : Graph := ⟨{w},{len(g.labels)},0x{g.data():x}⟩")
        if w == 7:
            lookup = pack(4, (g.labels.get((0, i), 0) for i in range(128)))
            print(f"def start (i : Nat) := (0x{lookup:x} >>> (4*i))%16")
        else:
            print(f"def l{w} : Lift := ⟨{g.depth},0x{pack(14, g.codes):x}⟩")
            print("set_option maxHeartbeats 3000000 in")
            print(f"theorem check{w} : Checks g{w-1} g{w} l{w} := by decide +kernel")
        print()


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--block", type=int, choices=range(len(BLOCKS)))
    args = ap.parse_args()
    table = list(graphs())
    if args.block is not None:
        emit(table, args.block)
        return
    for g in table:
        print("Through site", 20+g.width, "vertices", len(g.labels), "rank", g.depth)
    print("Margin", sum(g.depth for g in table))


if __name__ == "__main__":
    main()
