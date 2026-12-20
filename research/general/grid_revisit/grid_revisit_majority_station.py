"""Stationary lookup with a generated population address.

One input pin per vote and one per table element. The first marked
sample uses a fixed set of physical sites for every input length.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit import grid_revisit_majority_lookup as q
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


BLOCK = "W"+"O"*26


def time(n, j):
    return 201+4536*n+984*j


def pin(n, j, lane):
    if lane == "vote" and 0 <= j < n:
        return -26+2106*n-6642*j
    if lane in ("D", "E") and 0 <= j <= n:
        return (-26 if lane == "D" else -306)-4536*n-984*j
    raise ValueError("invalid lookup lane or index")


def install(votes: str, data: str, other: str) -> Row:
    n = len(binary(votes))
    if len(data) != n+1 or len(other) != n+1:
        raise ValueError("each table lane must have n+1 entries for n votes")
    bits = "".join(v+"0"*26 for v in votes)
    x = q.install(BLOCK*n, bits, data, other)
    return Row(x.data, x.start-78*(4*(n+1)-1))


@dataclass(frozen=True)
class Access:
    index: int
    tick: int
    selected: int
    combined: int
    carry: int


def observe(row: Row, n: int, *, backend="auto", flip_at=None):
    """Measure the six fixed sites. The caller need only supply the length."""
    if n < 0 or (flip_at is not None and not 0 <= flip_at <= n):
        raise ValueError("invalid size or diagnostic index")
    flip = None if flip_at is None else (time(n, flip_at), 0)
    offsets = [(0, 0), (4, 4), (168, -78), (172, -74), (336, -156), (340, -152)]
    windows = ((time(n, j)+dt, site, 1) for j in range(n+1) for dt, site in offsets)
    engine, raw = sample(row, windows, backend, flip=flip)
    for j in range(n+1):
        d, mark, result, ready, active, low = map(int, raw[6*j:6*j+6])
        selected = mark if flip_at is None else j == flip_at
        if selected:
            if not ready or not active:
                raise RuntimeError("missing follow-up")
            return engine, Access(j, time(n, j), d, result, 1-low)
        if (d, mark, result, ready, active, low) != (1, 0, 1, 0, 1, 0):
            raise RuntimeError("unexpected early response")
    raise RuntimeError("no marked access")


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("votes", nargs="?", default="101")
    ap.add_argument("data", nargs="?", default="0010")
    ap.add_argument("other", nargs="?", default="1101")
    ap.add_argument("--backend", default="auto")
    ap.add_argument("--flip", action="store_true")
    opt = ap.parse_args()
    row = install(opt.votes, opt.data, opt.other)
    n = len(opt.votes)
    engine, result = observe(row, n, backend=opt.backend)
    print("runner", engine, "sites", len(row.data))
    print("ordinary", result)
    # Only check the population after the complete orbit replay.
    want = opt.votes.count("1")
    d, e = int(opt.data[want]), int(opt.other[want])
    if result != Access(want, time(n, want), d, d | e, d | e):
        raise RuntimeError("lookup mismatch")
    if opt.flip:
        _, trial = observe(row, n, backend=opt.backend, flip_at=result.index)
        print("diagnostic", trial)
        if trial != Access(want, time(n, want), d, (1-d) | e, (1-d) | e):
            raise RuntimeError("diagnostic mismatch")


if __name__ == "__main__":
    main()
