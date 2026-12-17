"""Read live padded frames from residue paths without source transitions."""
from argparse import ArgumentParser

from research.compass_bell.crest_padded import compass_bell_crest_padded as padded
from research.compass_bell.crest_pilot import compass_bell_crest_pilot as pilot
from research.compass_bell.crest_scope import compass_bell_crest_scope as scope
from research.compass_bell.crest_uniform import compass_bell_crest_uniform as uniform
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program


def project(p, mark, w, depth):
    """Each address follows one path, carrying four bounded residues."""
    if depth < 0:
        raise ValueError("negative depth")
    size = len(p.rules)
    width = padded.width(p)
    stride, weight = uniform.residues(p, mark)
    stop, total = len(w) % size, w.count("1") % size
    phase = 0
    for _ in range(depth):
        phase, stop, total = stop, (stop+stride*total) % size, (weight*total) % size

    def cell(i):
        root, pos = divmod(i, width**depth)
        if root >= len(w):
            return "-"
        q = root % size
        r, n = len(w) % size, w.count("1") % size
        rank = w[:root].count("1") % size
        b = w[root]
        for d in reversed(range(depth)):
            if b == "0":
                return "-"
            bit, pos = divmod(pos, width**d)
            rule = p.rules[q]
            if bit >= len(rule):
                return "-"
            b = rule[bit]
            q = (r+stride*rank+bit) % size
            rank = (weight*rank+rule[:bit].count("1")) % size
            r, n = (r+stride*n) % size, (weight*n) % size
        return b

    slots = max(1, len(w))*width**depth
    return phase, "".join(cell(i) for i in range(slots))


def read(p, mark, height, window):
    raw = scope.recover(window)
    if raw is None:
        return None
    z, k = raw
    n = len(z)//3//(padded.offset(p, 1, height)+1)
    w = z[len(z)-3*n::3]
    d = next((i for i in range(k+1) if padded.offset(p, n, i) == k), 0)
    return project(p, mark, w, d)


def replay(p, mark, w, depth, backend="auto", *, trial=False):
    if depth < 0:
        raise ValueError("negative depth")
    if trial:
        if p != pilot.PILOT or mark != 2:
            raise ValueError("pilot table required")
        height = 3
        z = pilot.address(w)
    else:
        layers = uniform.routing(p, mark)
        height = len(layers)
        z = uniform.address(uniform.requests(p, layers, w), w)
    k = padded.offset(p, len(w), depth)
    r = scope.radius(len(z), k)
    _, (view,) = sample(scope.board(z), [(286*k, -r, 2*r+1)], backend)
    got = read(p, mark, height, view)
    _, first = uniform.source(p, mark, w, height)
    if first is not None and depth > first:
        raise ValueError("checkpoint after first report")
    if got != padded.frame(p, w, depth):
        raise AssertionError(("decoded", got, w, depth))
    return got


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tape", nargs="?", default="100")
    parser.add_argument("--rules")
    parser.add_argument("--mark", type=int, default=2)
    parser.add_argument("--depth", type=int, default=2)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    table = pilot.PILOT if args.rules is None else Program(tuple(args.rules.split(",")))
    print(replay(table, args.mark, args.tape, args.depth, args.backend, trial=args.rules is None))
