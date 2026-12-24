"""The period-65 western controller and direct samples from untouched rows."""

import argparse
from functools import cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


# Both fragments are written outwards, from site -1 toward the west.
EDGE = "00110"
PERIOD = "10000000110000010110001100110101110101000101011011010010010111111"
PROFILE = EDGE+PERIOD
TABLE = 0x2138213a2138313a


def row(value):
    if value < 0:
        raise ValueError("expected an unsigned eastern word")
    return Row(EDGE[::-1]+bin(value)[2:][::-1], -len(EDGE), PERIOD)


def gate(word):
    return (TABLE >> (word & 63)) & 1


def advance(word):
    """An independent one-block calculation. The contact shifts one left."""
    z = int(PROFILE[:16], 2) | (word << 16)
    for _ in range(8):
        z ^= (z >> 1) | (z >> 2)
    return z >> 7


def uses(word):
    return gate(word) != gate(word ^ 1)


def sets(word):
    return gate(word) == gate(word ^ 1) == 1


@cache
def ranks(bits, event):
    """Discard all but the bits needed at a visit and regenerate all
    possible right contexts independently. This overestimates reachability.
    """
    width = 1 << bits
    following = [set() for _ in range(width)]
    for v, choices in enumerate(following):
        if not event(v):
            choices.update(advance(v + width*r) % width for r in range(128))
    heights = (0,)*width
    for _ in range(width+1):
        updated = tuple(1+max((heights[q] for q in choices), default=-1)
                        for choices in following)
        if heights == updated:
            return heights
        heights = updated
    raise ArithmeticError("cycle without the required event")


def nibble_table(values):
    return sum(value << (4*i) for i, value in enumerate(values))


def replay(value, rounds, backend="auto", *, full=False):
    """Verify the west, the gate, the ranks and optionally the entire word."""
    if rounds < 0:
        raise ValueError("expected nonnegative turn count")
    width = len(PROFILE)
    windows = [(8*j, -j-width, width+(value.bit_length()+9*j+16 if full else 16))
               for j in range(rounds+1)]
    engine, blocks = sample(row(value), windows, backend)
    use = ranks(6, uses)
    high = ranks(9, sets)
    pins = []
    for j, block in enumerate(blocks):
        if block[:width] != PROFILE[::-1]:
            raise ArithmeticError(("restored west", j))
        word = int(block[width:][::-1], 2)
        if full:
            if value != word:
                raise ArithmeticError(("full register", j))
            value = advance(value)
        if pins:
            prev = pins[-1]
            if (word & 1) != gate(prev):
                raise ArithmeticError(("feedback", j))
            for event, rank in ((uses, use), (sets, high)):
                if not event(prev) and rank[word % len(rank)] >= rank[prev % len(rank)]:
                    raise ArithmeticError(("rank", j))
        pins.append(word & 65535)
    return engine, pins


def compare(q, left, right):
    """First different raw contact and first isolated returned bit."""
    first = isolated = None
    for j, (u, v) in enumerate(zip(left, right)):
        if first is None and (u ^ v) & 1:
            first = j
        if (u ^ v) & 63 == 1 and uses(u):
            isolated = j
            break
    if first is None or q > 7*first:
        raise ArithmeticError(("missing or too early", q, first))
    return first, isolated


def check(deep=False, backend="auto"):
    use, high = ranks(6, uses), ranks(9, sets)
    print("maximum ranks", max(use), max(high))
    print("use", hex(nibble_table(use)))
    print("set", hex(nibble_table(high)))
    for w in (0, 1, 64, 4361, 2**50+33):
        replay(w, 64, backend, full=True)
    addresses = (128, 256, 512, 1024)
    if deep:
        addresses += (2048, 4096, 8192, 16384, 32768, 65536)
    engine, base = replay(0, addresses[-1], backend)
    print(engine, "through tick", 8*(len(base)-1))
    print("address first-turn first-tick isolated-turn")
    for q in addresses:
        _, probe = replay(1 << q, q, backend)
        j, k = compare(q, base, probe)
        print(q, j, 8*j, k, flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--deep", action="store_true")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    check(args.deep, args.backend)


if __name__ == "__main__":
    main()
