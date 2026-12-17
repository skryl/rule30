"""Read the same fifteen Rule 30 sites on every tick of (ε, ε, 011)."""

from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.tag_relay_apex.tag.tag_relay_apex_tag import PERIOD, WORDS, board, step

START = -894
PATTERN = "111101100110001"
COLUMN = "10011100101"
OFFSET = 2107


def column(value):
    """Read −884 for eleven ticks from a packed cone beginning at −894."""
    bits = []
    for j in range(len(COLUMN)):
        bits.append(str((value >> (10-j)) & 1))
        # Packed position zero advances one site to the east on each step.
        value ^= (value >> 1) | (value >> 2)
    return "".join(bits)


def replay(i, visits=6, *, left="0", right="0", backend="auto"):
    """Tabulate all hits on a real orbit, then compare against the source.

    One additional scheduled command covers the western edge of the last
    cone. The row is evolved continuously, including across command joins.
    """
    if visits < 1:
        raise ValueError("expected at least one visit")
    row = board(i, visits+1, left=left, right=right, backend=backend)
    ticks = PERIOD*visits
    windows = ((t, START, len(PATTERN)) for t in range(ticks))
    engine, raw = sample(row, windows, backend)
    hits = tuple(t for t, v in enumerate(raw) if v == PATTERN)
    expected = []
    w = WORDS[i]
    for k in range(visits):
        if not w:
            expected.append(PERIOD*k + OFFSET)
        w = step(w, k)
    if hits != tuple(expected):
        raise AssertionError((WORDS[i], hits, expected))
    return engine, ticks, hits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("initial", choices=WORDS, nargs="?", default="01")
    parser.add_argument("--visits", type=int, default=6)
    args = parser.parse_args()
    name, ticks, matches = replay(WORDS.index(args.initial), args.visits)
    print(f"{ticks} ticks ({name}), sites {START}..{START + len(PATTERN) - 1}")
    print(f"{PATTERN} at ticks {matches}")
