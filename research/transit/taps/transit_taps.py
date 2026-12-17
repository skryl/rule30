"""Period doubling under repeated controlled actions.

Bit zero is nearest the supplied boundary. The three-state law is
for a uniform action of zero clock residue on a fixed-width strip.
"""

from __future__ import annotations

from collections import Counter
from collections.abc import Sequence
from fractions import Fraction


CLEAR, ONE, BLOCKED = range(3)
ADVANCE = ((CLEAR, ONE), (CLEAR, BLOCKED), (ONE, None))


def simulate(coins: Sequence[int]) -> tuple[int, ...]:
    """Convert one coin per cell into a valid doubling sequence."""
    state = CLEAR
    out = []
    for bit in coins:
        if bit not in (0, 1):
            raise ValueError("nonbinary coin")
        tap = bit if state != BLOCKED else 0
        state = ADVANCE[state][tap]
        out.append(tap)
    return tuple(out)


def periods(table: Sequence[int], initial: int) -> tuple[int, ...]:
    """Return the first return times of successive prefixes, starting at width zero."""
    width = len(table).bit_length() - 1
    if width < 0 or len(table) != 1 << width or not 0 <= initial < len(table):
        raise ValueError("invalid table width or initial state")
    x, times, left = initial, [1], width
    for t in range(1, len(table) + 1):
        x = table[x]
        while left and (x ^ initial) & ((1 << len(times)) - 1) == 0:
            left -= 1
            times.append(t)
        if not left:
            return tuple(times)
    raise ValueError("state did not return")


def decisions(table: Sequence[int], initial: int) -> tuple[int, ...]:
    times = periods(table, initial)
    return tuple(int(a != b) for a, b in zip(times, times[1:]))


def distribution(n: int) -> Counter[int]:
    """Counts by base-two period exponent among the 2**n coin strings."""
    if n < 0:
        raise ValueError("negative width")
    population = Counter({(CLEAR, 0): 1})
    for _ in range(n):
        nxt = Counter()
        for (state, k), count in population.items():
            for bit in (0, 1):
                tap = bit if state != BLOCKED else 0
                nxt[ADVANCE[state][tap], k + tap] += count
        population = nxt
    result = Counter()
    for (_, k), count in population.items():
        result[k] += count
    return result


def mean(n: int) -> Fraction:
    return Fraction(sum(k * v for k, v in distribution(n).items()), 1 << n)


def fastest(n: int) -> tuple[int, ...]:
    """Increment the counter on cells 0, 1, 3, 5, ..."""
    if n < 0:
        raise ValueError("negative width")
    output = []
    for x in range(1 << n):
        y = x
        for i in [0] + list(range(1, n, 2)) if n else []:
            y ^= 1 << i
            if not (x >> i) & 1:
                break
        output.append(y)
    return tuple(output)


if __name__ == "__main__":
    print("width   mean exponent   maximum exponent")
    for width in (1, 2, 3, 4, 8, 16, 32, 64, 128, 256):
        print(f"{width:5} {float(mean(width)):15.7f} {max(distribution(width)):18}")
