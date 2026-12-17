"""Replay Bobbin's short prefix-extension tests with the original FIFO.

A crossing of an input letter with its own descendants determines
a new suffix queue. Its length is unrestricted in the theorem.
Only the one-letter crossing seeds need exhaustive inspection here.
"""
from functools import cache
from itertools import product
from typing import NamedTuple

from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive


class Meter(NamedTuple):
    fast: bool
    weights: tuple[int, ...]


@cache
def alphabet(s):
    """Greatest closed set of individually phase-preserving letters."""
    good = frozenset(range(5))
    while True:
        reduced = frozenset(r for r in good
                            for q, y in (drive(s, (r,)),)
                            if q == s and good.issuperset(y))
        if reduced == good:
            return good
        good = reduced


@cache
def meter(s):
    """Find the weights independently of Lean's table."""
    chars = sorted(alphabet(s))
    outputs = [drive(s, (r,))[1] for r in chars]
    for fees in product(range(1, 6), repeat=len(chars)):
        weights = [0]*5
        for r, fee in zip(chars, fees):
            weights[r] = fee
        totals = [sum(weights[r] for r in word) for word in outputs]
        if all(b < 2*a for a, b in zip(fees, totals)):
            return Meter(False, tuple(weights))
        if all(2*a < b < 3*a for a, b in zip(fees, totals)):
            return Meter(True, tuple(weights))
    raise AssertionError(f"no small weights for {s}")


class Route(NamedTuple):
    generations: int
    consumed: int
    peak: int
    phases: tuple[int, ...]
    word: tuple[int, ...]
    closes: bool


def trace(s, w, start=None):
    """Follow successive full generations, stopping at a closed alphabet."""
    peak = consumed = 0
    closes = True
    for n in range(59):
        if start is not None:
            closes &= start[0:1]+s == start+start[0:1]
        if not w or alphabet(s).issuperset(w):
            if w:
                meter(s)
            return Route(n, consumed, peak, s, w, closes)
        peak = max(peak, len(w))
        consumed += len(w)
        s, w = drive(s, w)
    raise AssertionError("suffix still active after 58 generations")


def inspect(s, w):
    """Test whether the first phase history repeats forever.

    Requires a nonempty history of at most four phases and an initial
    prefix extension. The return value records the steady suffix route.
    """
    if not 1 <= len(s) <= 4:
        raise ValueError("expected one to four phases")
    q, output = drive(s, w)
    if output[:len(w)] != w:
        raise ValueError("output does not extend the input")
    return trace(q, output[len(w):], start=s)


def seeds(k):
    """Enumerate nonempty suffixes after all possible last crossings."""
    for s in product(range(5), repeat=k):
        for r in range(5):
            q, word = drive(s, (r,))
            for j, c in enumerate(word[:-1]):
                if r == c:
                    yield s, r, j, q, word[j+1:]


class Summary(NamedTuple):
    trials: int
    empty: int
    alphabets: int
    generations: int
    consumed: int
    peak: int


def census(k):
    runs = [trace(q, w) for _, _, _, q, w in seeds(k)]
    return Summary(len(runs), sum(not t.word for t in runs),
                   len({t.phases for t in runs if t.word}),
                   max(t.generations for t in runs),
                   sum(t.consumed for t in runs), max(t.peak for t in runs))


if __name__ == "__main__":
    for length in range(1, 5):
        print(length, census(length))
