"""Finite ternary traces on two adjacent sites of ordinary Rule 30."""

from itertools import product

from research.coupler.dual.coupler_dual import advance


ENDINGS = ("00 02 10 11", "00 02 20 21", "00 01 20 22")


def grow(words):
    """Generate the full next language from its predecessor."""
    result = set()
    for word in words:
        left = advance(word)
        result.update(left+right for right in ENDINGS[int(word[-1])].split())
    return result


def language(n):
    if n <= 0:
        raise ValueError("positive length required")
    words = set("012")
    for _ in range(n-1):
        words = grow(words)
    return words


def unrestricted(n, depth):
    """All depth-step images, starting from every length-(n+depth) word."""
    if n <= 0 or depth < 0:
        raise ValueError("positive length and nonnegative depth required")
    words = {"".join(w) for w in product("012", repeat=n+depth)}
    for _ in range(depth):
        words = {advance(w) for w in words}
    return words


def physical(n):
    """Independent exact 2n-bit cones with the observed pair centered."""
    if n <= 0:
        raise ValueError("positive length required")
    words = set()
    for seed in range(4**n):
        x = seed
        word = []
        for i in range(n-1, -1, -1):
            word.append("0" if x >> i & 1 else "1" if x >> (i+1) & 1 else "2")
            x ^= (x >> 1) | (x >> 2)
        words.add("".join(word))
    return words
