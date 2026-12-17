"""Recover the Holly phase and the missing pulse from an unphased sensor block."""

from argparse import ArgumentParser
from pathlib import Path
from sys import stdin

from research.hidden_tile.holly_home.hidden_tile_holly_home import PERIOD
from research.general.rule30.rule30 import binary

LOWS = (0, 390, 431, 440, 18267, 18308, 18317)
HIGHS = tuple(range(101, 171*101+1, 101))


def matches(block):
    """All candidate blanks at once, indexed as low bits first."""
    if len(binary(block)) != PERIOD:
        raise ValueError(f"expected exactly {PERIOD} samples")
    word = int(block[::-1], 2)
    ring = word | (word << PERIOD)
    # Compute AND of 171 stock probes. Each doubling extends a run
    # of 1,2,...,64 ones. Two overlapping runs of 128 cover 171.
    good = ring >> 101
    for n in (1, 2, 4, 8, 16, 32, 64, 43):
        good &= good >> (101*n)
    for pos in LOWS:
        good &= ~(ring >> pos)
    return good & ((1 << PERIOD)-1)


def scan(block):
    """Return (starting clock phase, status) or None if there is no match.

    On a certified block exactly one phase matches. Status records
    whether the unique included return has register label 4.
    """
    good = matches(block)
    if not good:
        return None
    pos = (good & -good).bit_length()-1
    return (902-pos) % PERIOD, block[(pos+389) % PERIOD] == "0"


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("file", nargs="?", help="one block, earliest bit first (defaults to stdin)")
    args = p.parse_args()
    text = stdin.read() if args.file is None else Path(args.file).read_text()
    print(scan(text.strip()))
