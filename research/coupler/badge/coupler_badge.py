"""Input identifiers on arbitrary phases of a moving Rule 30 edge."""

from functools import lru_cache

from research.coupler.stamp.coupler_stamp import suffix
from research.general.rule30.rule30 import binary


def orbit(start, width):
    """Crest is bit zero. Site i west of it is bit i."""
    mask = (1 << width)-1
    state = start
    while True:
        yield state
        state ^= ((state << 1) | (state << 2)) & mask
        if state == start:
            return


def number(tag):
    return int(("1"+tag)[::-1], 2)


@lru_cache(maxsize=128)
def slot(s):
    """Use all nonidentity times within the finite orbit independently."""
    x = number(s)
    occupied = set()
    for y in orbit(x, len(s)+4):
        if y != x:
            d = x ^ y
            occupied.add((d & -d).bit_length()-1)
    return next(k for k in range(3) if len(s)+1+k not in occupied)


def tag(word):
    s = "0"
    for b in "".join("0"+a for a in binary(word))+"1":
        k = slot(s)
        s += "0"*k+b+"0"*(2-k)
    return s


@lru_cache(maxsize=128)
def phases(word):
    data = tag(word)
    return frozenset(orbit(number(data), len(data)+1))


def accepts(word, samples):
    n = 6*len(word)+5
    if len(samples) < n:
        raise ValueError("missing identifier samples")
    return sum(b << i for i, b in enumerate(suffix(samples[:n]))) in phases(word)
