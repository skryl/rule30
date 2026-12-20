"""Finite witnesses to CDM questions 5.6 and 5.9 for Boolean local rules.

Run with python3 -m research.general.lookup.cdm_split. A truth-table bit
index is 2*x + y. Windows here are indexed by their leftmost cell. The
output cell is (width - 1) // 2 sites to its right.
"""

from itertools import combinations, product

INPUTS = tuple(product("01", repeat=2))
BINARY = frozenset(range(16)) - {0, 15, 12, 10, 3, 5}
FIVE = frozenset("00011 01011 01100 01111 10011".split())
BLOCKS = (
    "yyyyy yyx11 yxxy1 y0x11 yyyxx yyy11 yxxyy yxx11 "
    "y00yx 011yx y00yy 0yx11 y00xx 0xy11 0yyxx y0011"
).split()
SEED = "x00001y11111"
TABLES = (3, 2, 13, 11, 6, 8, 5, 4, 1, 7, 14, 9)
TWELVE = frozenset("""
000001011111 000001111111 000011111110 000101111100
000101111110 000111111110 001011111000 001111111000
001111111100 010111111000 011111000001 011111100001
011111110000 100000101111 110000011111 110000111111
111000001011 111000001111 111000010111 111000011111
111100000101 111100001011 111111000010 111111110000
""".split())


def windows(seed, width, ring):
    """Concrete windows for each valuation, dropping partial line windows."""
    for x, y in INPUTS:
        row = seed.replace("x", x).replace("y", y)
        if ring:
            if len(row) < width:
                raise ValueError("ring smaller than the local rule")
            row += row[:width - 1]
        yield tuple(row[i:i + width] for i in range(len(row) - width + 1))


def read(seed, accepted, ring):
    """Encode the four observed bits of each window as a truth table."""
    width = len(next(iter(accepted)))
    columns = zip(*windows(seed, width, ring))
    return tuple(sum((w in accepted) << j for j, w in enumerate(col))
                 for col in columns)


def synthesize(seed, tables):
    """Infer the local rule on all rotated inputs of a full-width ring."""
    if len(seed) != len(tables):
        raise ValueError("one target per window")
    values = {}
    for j, row in enumerate(windows(seed, len(seed), True)):
        for w, table in zip(row, tables):
            value = (table >> j) & 1
            if values.setdefault(w, value) != value:
                raise ValueError("inconsistent target for repeated window")
    return frozenset(w for w in values if values[w])


def dies(accepted, streak):
    """Sufficient certificate. Every accepted word needs a streak of ones
    longer than any chain of overlapping accepted windows can produce.
    """
    if not all("1" * streak in w for w in accepted):
        return False
    ends = accepted
    for _ in range(streak - 1):
        tails = {w[1:] for w in ends}
        ends = {w for w in accepted if w[:-1] in tails}
    return not ends


def pairs(accepted):
    """All accepted words admitting two separate accepted 0→1 edits."""
    for w in sorted(accepted):
        edits = (j for j, bit in enumerate(w)
                 if bit == "0" and w[:j] + "1" + w[j + 1:] in accepted)
        for j, k in combinations(edits, 2):
            yield w, j, k


def verify():
    assert sum(1 << int(w, 2) for w in FIVE) == 563208
    assert dies(FIVE, 2)
    for ring in (False, True):
        assert read("".join(BLOCKS), FIVE, ring)[::5] == tuple(range(16))
    assert 5 < len(BINARY)
    assert SEED.count("x") == SEED.count("y") == 1
    assert len({w for row in windows(SEED, 12, True) for w in row}) == 48
    assert synthesize(SEED, TABLES) == TWELVE
    assert read(SEED, TWELVE, True) == TABLES
    assert set(TABLES) | {0, 15, 12, 10} == set(range(16))
    assert dies(TWELVE, 3)
    assert list(pairs(TWELVE)) == [
        ("110000011111", 2, 6), ("111000001011", 3, 9),
    ]
    assert all(12 - (k - j) < len(BINARY) for _, j, k in pairs(TWELVE))


if __name__ == "__main__":
    verify()
    print("Q5.6, middle cells", *read("".join(BLOCKS), FIVE, False)[::5])
    print("Q5.9, window starts", *read(SEED, TWELVE, True))
    print("Possible NAND base words and edited offsets", list(pairs(TWELVE)))
