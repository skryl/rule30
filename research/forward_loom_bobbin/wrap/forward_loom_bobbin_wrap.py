"""Replay the short Bobbin extension and Spool boundary checks.

The command queue below is auxiliary to the real residue FIFO.
It consumes one digit and appends all its descendants over the
specified history, updating the history at the same time.
"""
from collections import deque
from itertools import product
from typing import NamedTuple

from research.forward_loom_bobbin.clone.forward_loom_bobbin_clone import alphabet
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send
from research.forward_loom_bobbin.neutral.forward_loom_bobbin_neutral import drive

PULSE = (4, 3, 4, 3)
HIGH = (4, 4, 4, 4)


def crossings(k):
    for p in product(range(5), repeat=k):
        for r in range(5):
            q, y = drive(p, (r,))
            for j, c in enumerate(y):
                if r == c:
                    yield p, r, y[:j], q, y[j+1:]


class Walk(NamedTuple):
    pops: int
    erasable: int
    fours: int


def walk(p, r, a, q, b):
    """Check all partial consumptions, stopping at a closed alphabet."""
    pending = deque(b)
    silent = []
    pops = fours = 0
    while pending and not alphabet(q).issuperset(pending):
        if q == HIGH:
            fours += 1
            if send(4, pending).write == 4:
                raise AssertionError("a fifth four is possible")
        previous = q
        q, y = drive(q, (pending.popleft(),))
        if y:
            pending.extend(y)
            silent.clear()
        else:
            silent.append(previous)
        pops += 1
    if q == HIGH and (p, r, a, b) != (HIGH, 1, (), ()):
        raise AssertionError("unexpected terminal four")
    # A complete nonempty erasure must begin within the last sequence
    # of silent pops. Its last cursor must differ from its first.
    if pending:
        silent.clear()
    if q in silent:
        raise AssertionError("phase-preserving erasure")
    return Walk(pops, len(silent), fours)


class Report(NamedTuple):
    trials: int
    pops: int
    longest: int
    erasures: int
    longest_erasure: int
    fours: int


def survey(k):
    if not 1 <= k <= 4:
        raise ValueError("expected one to four phases")
    tests = [walk(*t) for t in crossings(k)]
    return Report(len(tests), sum(z.pops for z in tests), max(z.pops for z in tests),
                  sum(z.erasable for z in tests), max(z.erasable for z in tests),
                  sum(z.fours for z in tests))


if __name__ == "__main__":
    for length in range(1, 5):
        print(length, survey(length))
