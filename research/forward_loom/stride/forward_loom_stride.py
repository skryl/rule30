"""A common ordinary contact tick across all Duel inputs of one length.

The detector does not calculate the input-specific odd clock multiplier.
It appears in the separate raw Queue interpretation.
"""
from argparse import ArgumentParser
from functools import lru_cache

from research.compass_queue.overview.compass_queue import launch
from research.forward_loom.weights.forward_loom_weights import baseline, lead, middle
from research.general.sparse_tag.sparse_tag import deadline


@lru_cache(maxsize=16)
def common(length):
    if length < 56 or length % 14:
        raise ValueError("expected a whole number of frames, at least four")
    principal = baseline(length)
    total = 3
    for m in range(length//14-3):
        placed = principal+middle(length, m)
        total *= (placed+lead(length, 0))*(placed+lead(length, 1))
    return total


def ticks(length):
    return common(length) << 28


def template(length, b):
    if b not in (0, 1):
        raise ValueError("bad leading bit")
    t = common(length)
    address = 3*(length+3)
    return launch(address, str(int(b))) + (t << (address+2)) - t


def distance(length, count, polarity):
    reserve = ticks(length) << (3*length+24*(deadline(length)+3))
    return 2*(reserve+count)+polarity


def interpret(length, m, b):
    """Return the multiplier of the passive raw clock for this branch."""
    age = baseline(length)+middle(length, m)+lead(length, b)
    f, r = divmod(common(length), age)
    if r or f % 4 != 1:
        raise AssertionError("clock mismatch")
    return f


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("frames", type=int)
    frames = parser.parse_args().frames
    n = 14*frames
    print("contact time bit length", ticks(n).bit_length())
    print("position bit length", distance(n, 0, 0).bit_length())
