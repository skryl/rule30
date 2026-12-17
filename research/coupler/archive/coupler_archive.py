"""Finite checks for the MARCH KEEP age bound."""

from argparse import ArgumentParser
from itertools import combinations
from typing import NamedTuple

from research.moving_reel.march.moving_reel_march import HEAD, columns
from research.moving_reel.march_triple.moving_reel_march_triple import RECORD, install
from research.general.orbits.orbits import sample


def signature():
    it = columns()
    value = HEAD
    for _ in range(39):
        value = 2*value + (next(it)[0] & 1)
    return value


def possible(width, word):
    """Require all reliably determined cells to agree after one transfer."""
    state = word
    reliable = width
    for _ in range(26):
        reliable -= 2 - ((state >> (reliable-1)) & 1)
        state ^= (state >> 1) | (state >> 2)
    return ((state ^ (word >> 39)) & ((1 << min(width-39, reliable))-1)) == 0


def search():
    frontier = [signature()]
    counts = []
    for width in range(52, 108):
        good = [v for v in frontier if possible(width, v)]
        counts.append(len(good))
        frontier = [w for v in good for w in (v, v + (1 << width))]
    return counts


class Reading(NamedTuple):
    backend: str
    steps: int
    common: int
    ages: tuple[int, int]
    bits: tuple[int, int]


def replay(a, b, c, waits, backend="auto", *, east=""):
    """Find the deepest matching pair on one finite trajectory."""
    if waits < 1:
        raise ValueError("two ages require at least one wait")
    row = install(a, b, c, waits, east=east)
    width = 50 + len(east) + 39*(5+2*waits)
    windows = [(26*k, -13*k-52, width+52) for k in range(5, 6+2*waits, 2)]
    name, samples = sample(row, windows, backend)
    assert all(int(s[:52][::-1], 2) == signature() for s in samples)
    data = [int(s[52:][::-1], 2) for s in samples]
    assert all(word % (1 << 50) == RECORD[a+2*b+4*c] for word in data)
    assert len(set(data)) == len(data)

    def common(i, j):
        z = data[i] ^ data[j]
        return (z & -z).bit_length()-1

    depth, i, j = max((common(i, j), i, j) for i, j in combinations(range(waits+1), 2))
    return Reading(name, waits, depth, (i, j), (data[i] >> depth & 1, data[j] >> depth & 1))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--waits", type=int, default=64)
    args = cli.parse_args()
    counts = search()
    print("Surviving continuations", counts)
    print("Total", sum(counts))
    for j in range(8):
        print(j, replay(j & 1, j >> 1 & 1, j >> 2, args.waits))
