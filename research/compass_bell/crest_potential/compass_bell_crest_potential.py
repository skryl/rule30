"""Invariant phase offsets for local Rule 30 alarms on unequal cyclic-tag writes."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.compass_bell.crest_padded import compass_bell_crest_padded as padded
from research.compass_bell.crest_scope import compass_bell_crest_scope as scope
from research.compass_bell.crest_uniform.compass_bell_crest_uniform import address, source, Result
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, binary


@dataclass(frozen=True)
class Law:
    weight: tuple[int, ...]
    phi: tuple[int, ...]


def candidates(p, mark):
    """Solve potential differences over all connected components, trying each marked weight."""
    n = len(p.rules)
    if not 0 <= mark < n:
        raise ValueError("invalid mark")
    for free in range(n):
        weight = tuple(len(b) % n if q != mark else free for q, b in enumerate(p.rules))
        edges = [[] for _ in range(n)]
        for q, b in enumerate(p.rules):
            if q == mark:
                continue
            for r in range(n):
                w = sum(weight[(r+i) % n] for i, x in enumerate(b) if x == "1") % n
                t = (r + weight[q]) % n
                edges[r].append((t, w))
                edges[t].append((r, -w))
        phi = [None] * n
        ok = True
        for start in range(n):
            if phi[start] is not None:
                continue
            phi[start] = 0
            fringe = [start]
            while fringe:
                r = fringe.pop()
                for t, w in edges[r]:
                    value = (phi[r]+w) % n
                    if phi[t] is None:
                        phi[t] = value
                        fringe.append(t)
                    elif phi[t] != value:
                        ok = False
        if ok:
            yield Law(weight, tuple(phi))


def find(p, mark):
    law = next(candidates(p, mark), None)
    if law is None:
        raise ValueError("no phase potential")
    return law


def paint(w, n, phase, start, weight):
    roots = []
    b = start
    for i, x in enumerate(w):
        if x == "1":
            q = (phase+i) % n
            roots.append((q, b))
            b = (b+weight[q]) % n
    return roots, b


def routing(p, mark):
    """Build all p graphs from the program before reading any input bits."""
    n = len(p.rules)
    law = find(p, mark)
    tables = []
    for e in range(n):
        edges = {}
        for q, b in product(range(n), repeat=2):
            roots, _ = paint(p.rules[q], n, b, (e+law.phi[b]) % n, law.weight)
            edges[q, b] = set(roots)
        reached = {(mark, b) for b in range(n)}
        layers = []
        while True:
            layers.append(reached)
            later = reached | {z for z in edges if edges[z] & reached}
            if later == reached:
                break
            reached = later
        tables.append(layers)
    return law, tables


def labels(p, law, w):
    n = len(p.rules)
    r = len(w) % n
    roots, end = paint(binary(w), n, 0, r, law.weight)
    return roots, (end-law.phi[r]) % n


def requests(p, graph, w):
    law, tables = graph
    roots, e = labels(p, law, w)
    lines = []
    for d in range(max(map(len, tables))):
        allowed = tables[e][min(d, len(tables[e])-1)]
        line = "".join("1" if z in allowed else "0" for z in roots)
        lines.append(line.ljust(max(1, len(w))*padded.width(p)**d, "0"))
    return "".join(lines)


def project(p, law, w, d):
    """Read one frame using one initial label and d table lookups per cell."""
    if d < 0:
        raise ValueError("negative generation")
    n = len(p.rules)
    width = padded.width(p)
    _, e = labels(p, law, w)
    phase, end = 0, len(w) % n
    for _ in range(d):
        phase, end = end, (e+law.phi[end]) % n

    def cell(i):
        root, pos = divmod(i, width**d)
        if root >= len(w):
            return "-"
        _, b = paint(w[:root], n, 0, len(w) % n, law.weight)
        q = root % n
        x = w[root]
        for k in reversed(range(d)):
            if x == "0":
                return "-"
            digit, pos = divmod(pos, width**k)
            rule = p.rules[q]
            if digit >= len(rule):
                return "-"
            x = rule[digit]
            _, next_b = paint(rule[:digit], n, b, (e+law.phi[b]) % n, law.weight)
            q, b = (b+digit) % n, next_b
        return x
    return phase, "".join(cell(i) for i in range(max(1, len(w))*width**d))


def read(p, law, height, window):
    got = scope.recover(window)
    if got is None:
        return None
    z, k = got
    n = len(z)//3//(padded.offset(p, 1, height)+1)
    w = z[len(z)-3*n::3]
    d = next((i for i in range(k+1) if padded.offset(p, n, i) == k), 0)
    return project(p, law, w, d)


EXAMPLE = Program(("1010", "1", "1010", ""))


def replay(p, mark, w, depth=0, backend="auto"):
    if depth < 0:
        raise ValueError("negative depth")
    graph = routing(p, mark)
    law, tables = graph
    height = max(map(len, tables))
    slots = requests(p, graph, w)
    z = address(slots, w)
    row = scope.board(z)
    points = {}
    for d in range(depth+1):
        k = padded.offset(p, len(w), d)
        r = scope.radius(len(z), k)
        points[286*k] = (-r, 2*r+1)
    through = max(max(points), 286*len(slots))+40
    windows = [(t, *points.get(t, (-2, 20))) for t in range(through+1)]
    mode, rows = sample(row, windows, backend)
    frames = []
    sign = alarm = None
    for t, bits in enumerate(rows):
        if t in points:
            if sign is None:
                frames.append(read(p, law, height, bits))
            r = len(bits)//2
            bits = bits[r-2:r+18]
        if sign is None and bits[15:] == "11101":
            sign = t
        if alarm is None and bits[:4] == "0011":
            alarm = t
    for i, b in enumerate(slots):
        if rows[11+286*i][15:] != "1110"+b:
            raise AssertionError(("physical request", i))
        if b == "1":
            break
    command, gen = source(p, mark, w, height)
    if (sign is None) != (command is None) or alarm != (None if sign is None else sign+29):
        raise AssertionError(("reports", sign, alarm, command, gen))
    if gen is not None:
        lo = 286*padded.offset(p, len(w), gen)
        hi = 286*padded.offset(p, len(w), gen+1)
        if not lo < sign < alarm < hi:
            raise AssertionError(("interval", gen, sign, alarm))
    last = depth if gen is None else min(gen, depth)
    if frames != [padded.frame(p, w, d) for d in range(last+1)]:
        raise AssertionError(("frames", frames))
    return Result(mode, height, len(row.data), command, gen, sign, alarm, tuple(frames))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tape", nargs="?", default="01")
    parser.add_argument("--rules", default=",".join(EXAMPLE.rules))
    parser.add_argument("--mark", type=int, default=3)
    parser.add_argument("--depth", type=int, default=2)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    table = Program(tuple(args.rules.split(",")))
    print(replay(table, args.mark, args.tape, args.depth, args.backend))
