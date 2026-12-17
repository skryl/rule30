"""Symbolic placement of the one-record Queue contact and Balance script."""

from argparse import ArgumentParser

from research.forward_loom.balance.forward_loom_balance import record
from research.forward_loom.phase.forward_loom_phase import PERIOD
from research.general.sparse_tag.sparse_tag import deadline

FIRST = {"U": 2513173629220, "D": 2513169434932, "E": 2515316918564}
LAST = {"U": 1198374, "D": 1198388, "E": 1199396}


def weights(xs, table, width):
    return sum(table[letter] << (width*i) for i, letter in enumerate(xs))


def schedule(xs):
    """Number of strobes, using every frame after the leading D/E."""
    if set(xs) - set(FIRST):
        raise ValueError("expected U, D and E")
    n = 14*(len(xs)+1)
    a = 2515316918565 + (weights(xs, FIRST, 42) << 42)
    b = 2343 + (weights(xs, LAST, 21) << 12)
    return (b << (3*(n+3))) - a


def geometry(xs, polarity):
    """Placement at the carrier. Polarity depends on length only."""
    if polarity not in (0, 1):
        raise ValueError("expected binary polarity")
    word = record(xs)
    n = 14*(len(xs)+2)
    budget = PERIOD << (3*n+24*(deadline(n)+3))
    t = PERIOD * schedule(xs+"E")
    checks = 2*budget + 4*len(xs) + 1
    turns = len(xs) + int(not polarity)
    k = budget + 2*len(xs)
    pin = 1165 + 24732*checks + 288*turns
    stop = 1085 + 80163*checks + 954*turns + 4203*k
    return word, t, pin, t+stop+612


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("xs", help="interior U/D letters")
    args = parser.parse_args()
    for phase in (0, 1):
        script, tick, site, edge = geometry(args.xs, phase)
        print("polarity", phase, "script", script)
        print("bit lengths for tick, site and return time",
              tick.bit_length(), site.bit_length(), edge.bit_length())
