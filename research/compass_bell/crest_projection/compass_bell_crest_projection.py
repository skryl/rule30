"""Read each padded source slot by one path through the static table."""
from argparse import ArgumentParser

from research.compass_bell.crest_padded import compass_bell_crest_padded as padded
from research.compass_bell.crest_scope import compass_bell_crest_scope as scope
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program


def cell(p, w, d, i):
    """Only w[i // W**d] affects this slot for a fixed input length."""
    if min(d, i) < 0:
        raise ValueError("negative index or generation")
    width = padded.width(p)
    size = len(p.rules)
    root, index = divmod(i, width**d)
    if root >= len(w):
        return "-"
    b = w[root]
    q = root % size
    for k in reversed(range(d)):
        if b == "0":
            return "-"
        j, index = divmod(index, width**k)
        if j >= len(p.rules[q]):
            return "-"
        b = p.rules[q][j]
        q = (len(w)+j) % size
    return b


def project(p, w, d):
    size = max(1, len(w))*padded.width(p)**d
    q = len(w) % len(p.rules) if d else 0
    return q, "".join(cell(p, w, d, i) for i in range(size))


def read(p, window):
    saved = scope.recover(window)
    if saved is None:
        return None
    z, k = saved
    n = len(z)//3//(padded.offset(p, 1, len(p.rules))+1)
    w = z[len(z)-3*n::3]
    d = next((j for j in range(k+1) if padded.offset(p, n, j) == k), 0)
    return project(p, w, d)


def replay(p, mark, w, d, backend="auto"):
    """A single finite read, cross-checked after observation by a source run."""
    if d < 0:
        raise ValueError("negative depth")
    z = padded.address(p, mark, w)
    k = padded.offset(p, len(w), d)
    r = scope.radius(len(z), k)
    _, (view,) = sample(scope.board(z), [(286*k, -r, 2*r+1)], backend)
    got = read(p, view)
    _, first, _ = padded.aligned.source(p, mark, w)
    if first is not None and d > first:
        raise ValueError("checkpoint after the first report")
    if got != padded.frame(p, w, d):
        raise AssertionError(("projected", got, w, d))
    return got


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tape", nargs="?", default="10")
    parser.add_argument("--rules", default="01,1")
    parser.add_argument("--mark", type=int, default=1)
    parser.add_argument("--depth", type=int, default=1)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(Program(tuple(args.rules.split(","))), args.mark, args.tape,
                 args.depth, args.backend))
