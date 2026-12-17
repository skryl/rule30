"""A control experiment for a width-dependent external reader.

Bit 0 is the rightmost live cell. The test takes the current finite row only.
See README.md for the proof, including the scope of the comparison.
"""

from collections.abc import Callable


def seed(index: int) -> int:
    """Put two ones 3 * 2**index sites apart. Use small indices for replay."""
    if index < 0:
        raise ValueError("Expect a nonnegative input index")
    return 1 | (1 << (3 << index))


def tick(row: int) -> int:
    """One Rule 60 update, left XOR center. The right edge advances one site."""
    return row ^ (row << 1)


def valuation(n: int) -> int:
    """Number of trailing zero bits of a positive integer."""
    if n < 1:
        raise ValueError("Expected a positive integer")
    return (n & -n).bit_length() - 1


def proposal(width: int) -> tuple[int, int]:
    """Decode W - 1 = 2**m * (2*q + 1) and h = v2(q + 1)."""
    m = valuation(width - 1)
    q = (width - 1) >> (m + 1)
    return m, valuation(q + 1)


def zero_block(row: int, n: int) -> bool:
    """Skip the rightmost 1 and inspect the next n cells."""
    return (row >> 1) & ((1 << n) - 1) == 0


def accepts(row: int, verify: Callable[[int, int], bool]) -> bool:
    """All candidate processing, including verify(m, h), is external."""
    width = row.bit_length()
    if width < 2 or not row & 1:
        return False
    m, h = proposal(width)
    budget = (width.bit_length() - 1).bit_length() - 1
    n = 1 << m
    return n <= budget and verify(m, h) and zero_block(row, n)


def main() -> None:
    print("Width 65541 proposes", proposal(65541), "(input, certificate)")
    print("input  ticks  rightmost first  test with an always-true verifier")
    for index in (1, 2, 3):
        row = seed(index)
        ticks = 65541 - row.bit_length()
        for _ in range(ticks):
            row = tick(row)
        bits = format(row & 31, '05b')[::-1]
        result = accepts(row, lambda m, h: True)
        print(f"{index:5}  {ticks:5}  {bits:16} {result}")
    for index in range(10):
        row = seed(index)
        for t in range(15000):
            m, _ = proposal(row.bit_length())
            if zero_block(row, 1 << m) != (index == m):
                raise AssertionError((index, t, m))
            row = tick(row)
    print("Checked input matching on 150,000 consecutive rows across ten inputs.")


if __name__ == "__main__":
    main()
