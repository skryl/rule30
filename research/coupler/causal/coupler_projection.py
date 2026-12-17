"""Finite screens for incoming words at a continuously quiet Canal station.

A fresh eastern bit is allowed at every step. Survival in a projected
graph is a necessary condition and may include spurious possibilities.
"""
from argparse import ArgumentParser
from functools import lru_cache

from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS


def column(offset, phase):
    """Canal bit at station+offset, indexed by the station's phase."""
    return COLUMNS[-offset % 533] >> (phase % 13) & 1


def advance(words, phase, width, offset=0):
    """Preserve the last intact column and evolve the next width cells."""
    center = column(offset, phase)
    required = column(offset+1, phase)
    top = 1 << (width-1)
    mask = 2*top-1
    out = set()
    for w in words:
        if not center and w & 1 != required:
            continue
        x = (w*2+center) ^ (w | w >> 1)
        out.add(x & mask)
        # A high last bit masks both values of the unknown neighbor.
        if not w & top:
            out.add((x ^ top) & mask)
    return out


def cycle(words, phase, width, offset=0):
    for t in range(13):
        words = advance(words, phase+t, width, offset)
    return words


def stationary(width, phase=11, offset=0):
    """Yield the maximal recurrent-history set at each successive width.

    At width n+1 a viable history projects into the set already found
    at n. Start with its two lifts and iterate full periods to equality.
    The projected set descends monotonically. No initial state is assumed.
    """
    states = {0}
    for k in range(1, width+1):
        high = 1 << (k-1)
        states = states | {x+high for x in states}
        while True:
            after = cycle(states, phase, k, offset)
            if after == states:
                break
            if not after < states:
                raise AssertionError("projection lost monotonicity")
            states = after
        yield states


@lru_cache(maxsize=1)
def histories():
    """Five-bit upper bounds after 0 through 16 ticks of quiet prehistory."""
    out = [(frozenset(range(32)),)*13]
    for _ in range(16):
        out.append(tuple(frozenset(advance(out[-1][(p-1) % 13], p-1, 5))
                         for p in range(13)))
    return tuple(out)


def predecessors(word, phase, width):
    """Pull a word back one step from all four possible eastern pairs."""
    center = CLOCK >> (phase % 13) & 1
    for east in range(4):
        candidate = east << (width-1)
        for i in range(width-1, -1, -1):
            bit = (word >> i ^ bool(candidate >> i & 3)) & 1
            if i:
                candidate |= bit << (i-1)
            elif bit == center and (center or not candidate & 1):
                yield candidate


def rejected(word, phase, width, quiet, retain):
    """First backward step excluding word. None means the screen is inconclusive.

    The exact predecessor of a width-w observation uses w+1 eastern
    cells. Dropping high bits beyond retain at every step can only add
    candidates. This variant needs at least five retained cells.
    """
    if not (5 <= width <= retain and 0 <= word < 1 << width and quiet >= 0):
        raise ValueError("invalid width, word, or history")
    depth = histories()
    if word % 32 not in depth[min(quiet, 16)][phase % 13]:
        return 0
    states = {word}
    for j in range(1, quiet+1):
        p = (phase-j) % 13
        keep = min(width+1, retain)
        support = depth[min(quiet-j, 16)][p]
        states = {y % (1 << keep) for x in states for y in predecessors(x, p, width)
                  if y % 32 in support}
        if not states:
            return j
        width = keep
    return None


def signatures(states, bits):
    """Projected words on the first 01 at phase 11."""
    return {x % (1 << bits) for x in states if x & 1}


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=20)
    parser.add_argument("--project", type=int, default=12)
    opt = parser.parse_args()
    if not 1 <= opt.project <= opt.width:
        parser.error("require 1 <= project <= width")
    for width, states in enumerate(stationary(opt.width), 1):
        if width >= opt.project:
            values = signatures(states, opt.project)
            print("width", width, "states", len(states), "signatures", len(values), flush=True)
    print("projected", *(hex(x) for x in sorted(values)))
    print("blank window excluded after", rejected(2, 9, 7, 16, 17), "reverse steps")


if __name__ == "__main__":
    main()
