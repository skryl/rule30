"""Rank and unrank the finite controlled Rule 30 actions.

Bit zero is nearest the supplied boundary. A control letter is 0 for
00, 1 for 01, or 2 for either 10 or 11. Action tables are indexed by
the initial strip value. These routines materialize all 2**m entries.
"""

from __future__ import annotations

from collections.abc import Iterable, Sequence


def clock_bits(m: int) -> int:
    if m < 0:
        raise ValueError("negative width")
    return max(0, (m - 1).bit_length() - 1)


def action_bits(m: int) -> int:
    """The group of m-bit actions has order 2**action_bits(m)."""
    h = clock_bits(m)
    return ((2 << m) + m + m // 2 - 2) // 3 + h


def gate_bits(i: int) -> int:
    return ((2 << i) + 2) // 3


def step(x: int, m: int, letter: int) -> int:
    if letter not in (0, 1, 2):
        raise ValueError("unknown effective control letter")
    return x ^ (((x << 1) | (x << 2) | (0, 1, 3)[letter]) & ((1 << m) - 1))


def scan(m: int, word: Iterable[int]) -> tuple[int, ...]:
    """Apply the same control list to every initial state."""
    table = tuple(range(1 << m))
    for letter in word:
        table = tuple(step(x, m, letter) for x in table)
    return table


def _width(table: Sequence[int]) -> int:
    n = len(table)
    if n == 0 or n & (n - 1):
        raise ValueError("table size must be a positive power of two")
    if any(not 0 <= y < n for y in table):
        raise ValueError("out-of-range table value")
    return n.bit_length() - 1


def _probe(table: Sequence[int], i: int, r: int, start: int = 0) -> int:
    """XOR the indicated output over a cube of varying inputs."""
    target = i + 2 * r
    addresses = [start]
    for j in range(i + 1, target, 2):
        addresses += [x ^ (1 << j) for x in addresses]
    result = 0
    for x in addresses:
        result ^= table[x] >> target
    return result & 1


def residue(table: Sequence[int]) -> int:
    """Extract the time residue. Validity of the table is checked by rank."""
    total = 0
    for j in range(clock_bits(_width(table))):
        r = 1 << j
        bit = _probe(table, 0, r) ^ _probe(table, 0, r, 1)
        total |= bit << j
    return total


def _unpack_gate(i: int, code: int) -> list[int]:
    if i <= 1:
        return [(code >> j) & 1 for j in range(1 << i)]
    size = 1 << (i - 1)
    low = [(code >> j) & 1 for j in range(size)]
    slope = _unpack_gate(i - 2, code >> size) * 2
    return low + [a ^ b for a, b in zip(low, slope)]


def _pack_gate(i: int, values: Sequence[int]) -> int:
    if i <= 1:
        return sum(b << j for j, b in enumerate(values))
    size = 1 << (i - 1)
    low = values[:size]
    slope = [a ^ b for a, b in zip(low, values[size:])]
    if slope[: size // 2] != slope[size // 2 :]:
        raise ValueError("inadmissible Boolean difference")
    return (sum(b << j for j, b in enumerate(low))
            | (_pack_gate(i - 2, slope[: size // 2]) << size))


def unrank(m: int, code: int) -> tuple[int, ...]:
    """Decode any valid index into the corresponding action table."""
    if not 0 <= code < 1 << action_bits(m):
        raise ValueError("invalid code")
    h = clock_bits(m)
    delay = code & ((1 << h) - 1)
    result = list(scan(m, [0] * delay))
    code >>= h
    for i in range(m):
        toggle = _unpack_gate(i, code)
        for x in range(1 << m):
            result[x] ^= toggle[x % len(toggle)] << i
        code >>= gate_bits(i)
    return tuple(result)


def rank(table: Sequence[int]) -> int:
    """Return the exact index, raising ValueError for unattainable tables."""
    m = _width(table)
    code = residue(table)
    h = clock_bits(m)
    delta = [x ^ y for x, y in zip(table, scan(m, [0] * code))]
    for i in range(m):
        values = [(x >> i) & 1 for x in delta]
        size = 1 << i
        if values != values[:size] * (1 << (m - i)):
            raise ValueError("table is not unitriangular")
        code |= _pack_gate(i, values[:size]) << h
        h += gate_bits(i)
    return code


def recover(table: Sequence[int], length: int) -> tuple[int, ...]:
    """Recover an effective word of given length at width at least twice it."""
    m = _width(table)
    if length < 0 or m < 2 * length:
        raise ValueError("need at least two cells per control letter")
    current = list(table)
    result = []
    for n in range(length, 0, -1):
        baseline = scan(m, [0] * n)
        low, high = (_probe(current, i, n - 1) ^ _probe(baseline, i, n - 1)
                     for i in (0, 1))
        if high and not low:
            raise ValueError("no such control word")
        letter = low + high
        result.append(letter)
        smaller = [0] * len(table)
        for x, y in enumerate(current):
            smaller[step(x, m, letter)] = y
        current = smaller
    if current != list(range(len(table))):
        raise ValueError("no such control word")
    return tuple(result)


if __name__ == "__main__":
    print("width  log2(order)  clock")
    for m in range(1, 14):
        print(f"{m:5} {action_bits(m):12} {1 << clock_bits(m):6}")
    sample = (2, 0, 1, 2)
    table = scan(8, sample)
    print("Recovered sequence", recover(table, len(sample)))
