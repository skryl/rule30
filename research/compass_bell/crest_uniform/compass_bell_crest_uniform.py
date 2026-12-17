"""Two ordinary alarms for equal length and population residues on unmarked writes."""
from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.compass_bell.crest_padded import compass_bell_crest_padded as padded
from research.compass_bell.crest_scope import compass_bell_crest_scope as scope
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, binary

EXAMPLE = Program(("101000", "1111110000", "101000", ""))


def residues(p, mark):
    n = len(p.rules)
    if not 0 <= mark < n:
        raise ValueError("invalid mark")
    allowed = {(len(r) % n, r.count("1") % n) for i, r in enumerate(p.rules) if i != mark}
    if len(allowed) > 1:
        raise ValueError("unmarked rules disagree on a residue")
    return next(iter(allowed), (0, 0))


def routing(p, mark):
    """Prepare all four-residue records before reading any input bit."""
    n = len(p.rules)
    stride, weight = residues(p, mark)
    vertices = set(product(range(n), repeat=4))
    edges = {}
    for key in vertices:
        q, r, count, rank = key
        positions = (i for i, b in enumerate(p.rules[q]) if b == "1")
        edges[key] = {((r+stride*rank+i) % n, (r+stride*count) % n,
                       (weight*count) % n, (weight*rank+j) % n)
                      for j, i in enumerate(positions)}
    reached = {key for key in vertices if key[0] == mark}
    layers = []
    while True:
        layers.append(reached)
        later = reached | {key for key in vertices if edges[key] & reached}
        if later == reached:
            return layers
        reached = later


def requests(p, layers, w):
    n = len(p.rules)
    positions = [i for i, b in enumerate(binary(w)) if b == "1"]
    roots = [(i % n, len(w) % n, len(positions) % n, j % n)
             for j, i in enumerate(positions)]
    lines = []
    for d, accepted in enumerate(layers):
        line = "".join("1" if z in accepted else "0" for z in roots)
        lines.append(line.ljust(max(1, len(w))*padded.width(p)**d, "0"))
    return "".join(lines)


def address(slots, w):
    return "".join("0"+b+"0" for b in slots)+"".join(b+"0"+b for b in w)


def read(p, height, view):
    state = scope.recover(view)
    if state is None:
        return None
    z, k = state
    n = len(z)//3//(padded.offset(p, 1, height)+1)
    w = z[len(z)-3*n::3]
    d = next((i for i in range(k+1) if padded.offset(p, n, i) == k), 0)
    return padded.frame(p, w, d)


def source(p, mark, w, height):
    """Direct forward execution through the finite comparison bound."""
    q = steps = 0
    for d in range(height):
        out = []
        for b in w:
            if b == "1":
                if q == mark:
                    return steps, d
                out.append(p.rules[q])
            q = (q+1) % len(p.rules)
            steps += 1
        w = "".join(out)
    return None, None


@dataclass(frozen=True)
class Result:
    backend: str
    height: int
    patch: int
    command: int | None
    generation: int | None
    sign: int | None
    alarm: int | None
    decoded: tuple[tuple[int, str], ...]


def replay(p, mark, w, depth=0, backend="auto"):
    if depth < 0:
        raise ValueError("negative depth")
    graph = routing(p, mark)
    height = len(graph)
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
                frames.append(read(p, height, bits))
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
    parser.add_argument("--depth", type=int, default=1)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    table = Program(tuple(args.rules.split(",")))
    print(replay(table, args.mark, args.tape, args.depth, args.backend))
