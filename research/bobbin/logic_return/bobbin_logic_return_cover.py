"""Finite obstructions to a fixed-sweep unary decrement up to phase equivalence."""
from argparse import ArgumentParser
from collections import deque
from functools import lru_cache
from itertools import product
from typing import NamedTuple

from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import send


class Witness(NamedTuple):
    before: tuple[int, ...]
    at_register: tuple[int, ...]
    copies: int


@lru_cache(maxsize=32768)
def mass(word):
    return len(word)+word.count(4)-word.count(3)


@lru_cache(maxsize=32768)
def emit(cursor, word):
    return send(cursor, word).ones


def verify(left, unit, right, proof):
    """Check all four premises of Countdown.witness, using the entire power."""
    if proof.copies < 1 or len(proof.before) != len(proof.at_register):
        return False
    middle = unit*proof.copies
    for p, q in zip(proof.before, proof.at_register):
        if not (0 <= p < 5 and 0 <= q < 5) or (p+left.count(3)) % 5 != q:
            return False
        left = emit(p, left)
        right = emit(q, right)
        middle = emit(q, middle)
    return not mass(left) and not mass(right) and mass(middle) > 0


def improve(left, unit, right, limit):
    """Look for a strict mass drop in the flanks with a productive power."""
    initial = mass(left)+mass(right)
    todo = deque([(left, unit, right, Witness((), (), 1))])
    seen = set()
    for _ in range(limit):
        if not todo:
            return None
        a, u, b, proof = todo.popleft()
        # When u shifts the cursor, five copies restore it. The new u then
        # really is the descendant of five times as many original copies.
        copies = 5 if u.count(3) % 5 else 1
        if copies*mass(u) > 2000:
            continue
        for q in range(5):
            p = (q-a.count(3)) % 5
            x, v, y = emit(p, a), emit(q, u*copies), emit(q, b)
            if not mass(v):
                continue
            new = Witness(proof.before+(p,), proof.at_register+(q,), proof.copies*copies)
            if mass(x)+mass(y) < initial:
                return x, v, y, new
            key = (x, y, v[:4])
            if key not in seen:
                seen.add(key)
                todo.append((x, v, y, new))
    return None


def find(left, unit, right, limit=500):
    """A missed search is inconclusive. Every returned witness is replayed."""
    if not mass(unit):
        return None
    a, u, b = left, unit, right
    proof = Witness((), (), 1)
    while mass(a)+mass(b):
        step = improve(a, u, b, limit)
        if step is None:
            return None
        a, u, b, extra = step
        proof = Witness(proof.before+extra.before, proof.at_register+extra.at_register,
                        proof.copies*extra.copies)
    if not verify(left, unit, right, proof):
        raise AssertionError('invalid obstruction')
    return proof


def survey(bound, unit=(0,)):
    if bound < 0:
        raise ValueError('expected a nonnegative bound')
    tested = hits = longest = largest = 0
    for n in range(bound+1):
        for word in product(range(5), repeat=n):
            for j in range(n+1):
                tested += 1
                proof = find(word[:j], unit, word[j:])
                if proof is not None:
                    hits += 1
                    longest = max(longest, len(proof.before))
                    largest = max(largest, proof.copies)
    return tested, hits, longest, largest


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--bound', type=int, default=4)
    args = parser.parse_args()
    print('tested, witnesses, longest history, most copies', survey(args.bound))


if __name__ == '__main__':
    main()
