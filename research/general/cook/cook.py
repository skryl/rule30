"""Freely translated spatial and single-cell temporal words.

The finite search bound is proved in Rule30/CookSearch.lean. An absent
word up to a user-specified time is not evidence of permanent absence.
"""

import argparse

from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row, binary


def interval(seed, length, t):
    """Inclusive physical range for the starting site of the word."""
    if length <= 0 or t < 0:
        raise ValueError("expected a nonempty word and nonnegative time")
    return (seed.start-t-length-len(seed.left),
            seed.start+len(seed.data)+t+length+len(seed.right))


def occurrences(seed: Row, word: str, last: int, temporal: bool = False):
    """Yield the leftmost hit in the checked interval for each start tick."""
    n = len(binary(word))
    lo, hi = interval(seed, n, last)
    end = last+n-1 if temporal else last
    origin = lo-end
    bits = cone(seed, origin, hi+end+n)
    state = int(bits[::-1], 2)
    history = [0]*(n if temporal else 1)
    full = (1 << (hi-lo+1))-1
    for u in range(end+1):
        history[u % len(history)] = state >> (lo-origin-u)
        t = u-len(history)+1
        if t >= 0:
            hits = full
            for k, b in enumerate(word):
                v = history[(t+k) % n] if temporal else history[0] >> k
                hits &= v if b == "1" else ~v
                if not hits:
                    break
            a, z = interval(seed, n, t)
            hits = (hits >> (a-lo)) & ((1 << (z-a+1))-1)
            if hits:
                yield t, a+(hits & -hits).bit_length()-1
        state ^= (state >> 1) | (state >> 2)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("patch", help="finite patch, left to right")
    cli.add_argument("word", help="nonempty pattern")
    cli.add_argument("last", type=int, help="last start tick to check")
    cli.add_argument("--temporal", action="store_true", help="read vertically")
    cli.add_argument("--start", type=int, default=0)
    cli.add_argument("--left", default="0", help="left period, read outwards")
    cli.add_argument("--right", default="0", help="right period, read outwards")
    args = cli.parse_args()
    row = Row(args.patch, args.start, args.left, args.right)
    hit = next(occurrences(row, args.word, args.last, args.temporal), None)
    if hit is None:
        print(f"No hit with start tick 0 through {args.last}")
    else:
        print(f"First hit starts at tick {hit[0]}, site {hit[1]}")
