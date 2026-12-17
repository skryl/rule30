"""Identify the live command from a fixed 24-site sample, with no phase input."""
from argparse import ArgumentParser
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.watch_head_canal.overview.watch_head_canal import CLOCK, tick
from research.watch_head_canal.dock.watch_head_canal_dock import OFFSETS, opening, patch, table, verify, verify_table, walk


def read(z):
    """Pack absolute sites 0 through 23, with the lowest site first."""
    address = {747: 4, 951019: 10, 5030635: 16}.get(z >> 1 & 0x7fffff)
    return None if address is None else (address, 1-(z & 1))


@lru_cache(None)
def lock():
    """Inspect the full reachable graph from the terminal state."""
    seen = set()
    todo = [(4, 747)]
    while todo:
        phase, x = todo.pop()
        if (phase, x) in seen:
            continue
        seen.add((phase, x))
        c = CLOCK >> phase & 1
        if not c and x & 1:
            raise AssertionError("terminal alarm")
        for b in (0, 1):
            y = tick(x | b << 11, c) & 2047
            if y == 747:
                raise AssertionError("label recurrence")
            todo.append(((phase+1) % 13, y))
    return len(seen)


@lru_cache(None)
def trace(m):
    if m not in (2, 3):
        raise ValueError("expected two or three letters")
    lock()
    verify_table(m)
    z = table(m)
    hits = []
    gap = OFFSETS[m-1]
    for d in range(gap+1):
        pair = read(z >> (gap-d))
        if pair is not None:
            hits.append((d, *pair))
        z = walk(z, 1)
    if hits != [(OFFSETS[i], 4+6*i, 0) for i in range(m)]:
        raise AssertionError(hits)
    return tuple(hits)


def reports(word, n=0):
    """Verify every reached label by the rightmost difference property."""
    m = len(word)
    expected = trace(m)
    out = []
    for i, v in enumerate(verify(word, n)):
        tick0, address, _ = expected[i]
        if tick0+opening(m, n) != v.tick or address != v.address:
            raise AssertionError(v)
        out.append((v.tick, address, 1-v.cell))
    return out


def ordinary(word, backend="auto"):
    if len(word) != 2:
        raise ValueError("ordinary replay requires two letters")
    row = patch(word)
    _, data = sample(row, ((i, 0, 24) for i in range(-row.start+1)), backend)
    out = []
    for t, value in enumerate(data):
        v = read(int(value[::-1], 2))
        if v is not None:
            out.append((t, *v))
            if v[1]:
                break
    return out


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="001")
    parser.add_argument("--padding", type=int, default=0)
    args = parser.parse_args()
    for report in reports(args.word, args.padding):
        print(*report)
