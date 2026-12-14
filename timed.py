"""Independent integer simulation for the stationary one-shot sampler.

The schedule compiler has no input for the data bits. Site i is packed
at bit i-start in the integer that evolves under Rule 30.
"""

from functools import lru_cache
from itertools import product

W = (14, 10, 3, 2, 2, 3, 9)
Q = (127, 192, 159, 16, 151, 92, 241, 5, 119, 204, 153, 17, 17, 153, 85)
PATTERN = sum(((Q[15 - i] >> 6) & 1) << i for i in range(1, 16))


@lru_cache(None)
def timer(n):
    """Left cells from site -7 outwards. Every later cell alternates."""
    if n < 0:
        raise ValueError("negative round")
    date = 27 + 8 * n
    y = bytearray([1])
    for t in range(date, -1, -1):
        x = bytearray([0 if t == date else (W[0] >> (t % 4)) & 1])
        right = (W[1] >> (t % 4)) & 1
        y += bytes((0, 1, 0))
        for bit in y:
            nxt = bit ^ (x[-1] | right)
            right = x[-1]
            x.append(nxt)
        y = x
    assert len(y) == 4 * (date + 1) + 1
    return bytes(y)


def compile_row(n, data, through):
    """Extend the finite row through the backward cone of site 9."""
    arm = timer(n)
    lo = -7 - (len(arm) - 1)
    hi = max(42 * (len(data) + 1), 9 + through)
    cells = bytearray(reversed(arm))
    cells.extend(W[i % 7] & 1 for i in range(-6, hi + 1))
    for i, value in enumerate((1, *data)):
        cells[8 + 42 * i - lo] = int(value)
    return lo, sum(bit << j for j, bit in enumerate(cells))


def simulate(n, data, extra=64):
    date = 27 + 8 * n
    lo, row = compile_row(n, data, date + extra)
    hits, answers = [], []
    for t in range(date + extra + 1):
        sample = row >> (-7 - lo)
        if sample & 3 == 2:
            hits.append(t)
        if sample & 0xffff == PATTERN:
            answers.append((t, (sample >> 16) & 1))
        # The omitted lower neighbor is frozen at zero.
        row = (row << 1) ^ (row | (row >> 1))
    assert hits == [date]
    assert len(answers) == 1 and answers[0][0] == date
    return answers[0][1]


if __name__ == "__main__":
    print("rounds     13 38 39 40 52")
    for a, b, c in product(range(2), repeat=3):
        out = [simulate(n, (a, b, c)) for n in (13, 38, 39, 40, 52)]
        assert out == [not a, a & b, not (a & b), not a or b, a | (b & c)]
        print((a, b, c), *out, sep="  ")
    print("detectors", format(PATTERN, "016b")[::-1] + "b")
