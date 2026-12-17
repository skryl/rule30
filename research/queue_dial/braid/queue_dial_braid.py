"""Equal-width XOR lifts and a pair of moving masks per stage.

The finite replay samples the depth-zero board only. Unbounded source
depths, all-time timing and all-time live silence are proved in Lean.
"""
from argparse import ArgumentParser
from functools import lru_cache

from research.copper.twice.copper_twice import age
from research.general.orbits.orbits import sample
from research.queue_dial.reach.queue_dial_reach import strip
from research.general.rule30.rule30 import Program, Row
from research.watch_head_canal.overview.watch_head_canal import WALL

PROGRAM = Program(("10", "0"))
START = -28
PERIOD = 1 << 15


def expand(w):
    i, blocks = 0, []
    while i < len(w):
        if w[i] == "1":
            if w[i:i+2] != "10":
                raise ValueError("expected a word of 0 and 10 blocks")
            blocks.append("10")
            i += 2
        else:
            blocks.append("0100")
            i += 1
    return "".join(blocks)


def source(n, x, y):
    """Directly step a cyclic tag execution across every generation."""
    if n < 0 or x not in (0, 1) or y not in (0, 1):
        raise ValueError("expected a depth and two bits")
    blocks = ("00", "10")
    u = "0"
    seeds = []
    for _ in range(n+1):
        seeds.append(u + blocks[x] + blocks[y] + u + "10")
        u = u + "10" + u
        v = tuple(map(expand, blocks))
        width = max(map(len, v))
        blocks = tuple(w.ljust(width, "0") for w in v)
    w = seeds[-1]
    k = 10 + sum(map(len, seeds[1:]))
    states = list(PROGRAM.states(w, k+4))
    pos = 0
    for tape in reversed(seeds):
        if states[pos] != (0, tape):
            raise AssertionError("bad full generation")
        pos += len(tape)
    if states[k-2] != (0, "0"*(x+y) + "10"):
        raise AssertionError("bad regenerated XOR")
    end = ["00", "0", ""] if x != y else ["10", "010", "10", "010", "10"]
    if [t for _, t in states[k:]] != end:
        raise AssertionError("terminal or productive alternative")
    return w, k, [age(k+d, tape)-age(0, w) for d, tape in enumerate(end[:3])]


def board(x, y):
    return Row("0"*8 + f"0{x}{y}1", -7, WALL)


@lru_cache(maxsize=4)
def rays(x, y):
    initial = sum(board(x, y)[i] << (i+64) for i in range(-64, 5))
    rows, taps, _ = strip(initial, 14)
    return [z >> (64+START) for z in rows], [t-64-START for t in taps]


@lru_cache(maxsize=2)
def masks(y):
    rows, taps = rays(1-y, y)
    times = source(0, 1-y, y)[2]
    return [(taps[r], rows[t] >> taps[r]) for r, t in zip((13, 13, 14), times)]


def replay(x, y, backend="auto", *, flip=False, full=False):
    row = board(x, y)
    dates = source(0, x, y)[2]
    if flip and x == y:
        raise ValueError("no terminal contact")
    _, taps = rays(x, y)
    cut = dates[1] if flip else 0
    change = (cut, cut+START+taps[12]) if flip else None
    horizon = PERIOD + cut
    sample_count = horizon if full else 256
    readings = [(t, t+START, 5-START) for t in range(sample_count)]
    if not full:
        readings += [(t, t+START, 5-START) for t in dates]
    mode, bits = sample(row, readings, backend, flip=change)
    known = {t: int(w[::-1], 2) for (t, _, _), w in zip(readings, bits)}
    z = rays(x, y)[0][0]
    start = z
    reports = [None]*3
    for t in range(horizon):
        if t in known and known[t] != z:
            raise AssertionError(("physical mismatch", t))
        if flip and t == cut:
            z ^= 1 << taps[12]
            start = z
            reports = [None]*3
        guard, a, b = ((z >> (i-START)) & 1 for i in (1, 2, 3))
        if a != b:
            for d, (lo, want) in enumerate(masks(guard ^ b)):
                if reports[d] is None and z >> lo == want:
                    reports[d] = t
        z ^= z >> 1 | z >> 2
    low = 1-START if x == y else 0
    if z >> low != start >> low or reports != (dates if x != y and not flip else [None]*3):
        raise AssertionError(("timing or return", x, y, flip, reports))
    return mode, reports


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    for a in (0, 1):
        for b in (0, 1):
            print(a, b, replay(a, b, full=args.full))
            if a != b:
                print("edit", replay(a, b, flip=True, full=args.full))
