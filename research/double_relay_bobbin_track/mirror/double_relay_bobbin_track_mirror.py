"""Modular witnesses for the moving-row obstruction on the fixed latch.

Compute whole Queue body residues symbolically in the repeated shared
payload, without materializing the payload or simulating enormous times.
"""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.double_relay.bobbin_script_deck import double_relay_bobbin_script_deck as deck
from research.double_relay_bobbin_track.latch.double_relay_bobbin_track_latch_layout import Layout, panel
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode
from research.compass_queue.overview.compass_queue import body

PROGRAM = (("decX", 1, 2), ("decY", 0, 3), ("halt",), ("incY", 3))
BASE = 8**8
ZERO = body(encode("0"))


@lru_cache(maxsize=1)
def layout():
    return Layout(deck.rows())


def input_word(x, y):
    """Compile exactly the initial shared binary word of the fixed script."""
    return panel(layout(), deck.initial(layout(), 0, (x, y, 0), deck.tape(PROGRAM)))


def geometric(q, n, modulus):
    """1 + q + ... + q**(n-1) modulo modulus. No inverses needed."""
    if n < 0 or modulus <= 0:
        raise ValueError("expected nonnegative length and a positive modulus")
    total = 0
    term = 1
    while n:
        if n & 1:
            total = (term + q*total) % modulus
        term = (term*(q+1)) % modulus
        q = q*q % modulus
        n >>= 1
    return total


def coefficient(word, modulus):
    """Sum BASE**i over every payload start i in a packed binary word.

    With N the common payload length and P the payload, the exact Queue
    body modulo m equals

        ZERO * geometric(BASE, word.bits, m) +
        coefficient(word, m) * (body(encode(P)) - body(encode("0"*N))).

    The equality of coefficients is conservative. It proves congruence
    for any fixed payload of this length. The traversal is iterative.
    """
    if modulus <= 0:
        raise ValueError("expected a positive modulus")
    cache, stack = {}, [word]
    while stack:
        node = stack[-1]
        if node not in cache:
            if node.children:
                unseen = [v for v in node.children if v not in cache]
                if unseen:
                    stack.extend(unseen)
                    continue
                total = 0
                for v in reversed(node.children):
                    total = (cache[v]+pow(BASE, v.bits, modulus)*total) % modulus
            elif node.blocks:
                q = pow(BASE, node.bits // node.blocks, modulus)
                total = geometric(q, node.blocks, modulus)
            else:
                total = 0
            cache[node] = total
        stack.pop()
    return cache[word]


def collision(k, modulus):
    """Find k <= a < b <= k+modulus without inspecting the payload.

    The difference between Y and X records is multiplied by the same
    geometric factor at both exponents. Shift and add to update the
    factor for 2**n-1 records when n increases by one.
    """
    if k < 0 or modulus <= 0:
        raise ValueError("expected a nonnegative prefix and a positive modulus")
    q = pow(BASE, layout().N + layout().width[7], modulus)
    assert layout().width[7] == layout().width[10]
    count = (1 << k)-1
    factor = geometric(q, count, modulus)
    stride = pow(q, count, modulus)
    seen = {}
    for b in range(k, k+modulus+1):
        if factor in seen:
            return seen[factor], b
        seen[factor] = b
        factor = (factor+stride*(1+q*factor)) % modulus
        stride = stride*stride*q % modulus
    raise AssertionError("pigeonhole failure")


class Witness(NamedTuple):
    a: int
    b: int
    bits: int
    common: int
    weight: int


def witness(k, modulus):
    a, b = collision(k, modulus)
    positive, quiet = input_word(a, b), input_word(b, a)
    if positive.bits != quiet.bits:
        raise AssertionError("different lengths")
    weight = coefficient(positive, modulus)
    if weight != coefficient(quiet, modulus):
        raise AssertionError("full packed words fail the congruence")
    # At least the 2**a X frames of the first bank are shared.
    common = (1 << a) * 8 * (layout().N + layout().width[7])
    if not k <= common <= 8*positive.bits:
        raise AssertionError("common-prefix lower bound")
    return Witness(a, b, 8*positive.bits, common, weight)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--prefix", type=int, default=4)
    parser.add_argument("--modulus", type=int, default=35)
    args = parser.parse_args()
    result = witness(args.prefix, args.modulus)
    print("CM2 halts at", (result.a, result.b), "and grows at", (result.b, result.a))
    print("Both CTS tapes contain", result.bits, "bits with at least", result.common, "in common")
    print("Both payload coefficients equal", result.weight, "modulo", args.modulus)
