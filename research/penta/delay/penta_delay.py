"""One autonomous late-to-early wire on Drum's moving pin."""
from argparse import ArgumentParser
from functools import lru_cache

from research.compass.four_signed.compass_four_signed import inverse
from research.general.orbits.orbits import sample
from research.penta.cord.penta_cord import bits
from research.penta.print.penta_print import PACKETS, SLOTS
from research.general.recurrent.recurrent import _evolve
from research.general.rule30.rule30 import Row, binary

TIP = 0x2D9AA99DD077ABC


def span(n):
    """Common commands restoring either phase 3 or phase 4 in n blocks."""
    if n < 5:
        raise ValueError("need at least five blocks")
    return ("00000" if n % 2 else "000010") + "11"*((n-5)//2)


@lru_cache(maxsize=8)
def prefix(a, n, backend):
    commands = span(a) + span(n-a-1)
    high = 0
    for c in commands:
        for op in SLOTS[int(c)]:
            high = _evolve(high << 19 | op, 13)
    # The complete backward cone for the requested nine cells.
    target = bits(TIP, 58) + bits(high, 57*len(commands))
    return inverse(39*len(commands), target, backend)


def board(a, n, b, east="", backend="auto"):
    if b not in (0, 1):
        raise ValueError("expected a digit")
    west = prefix(a, n, backend)
    return Row(west + bits(PACKETS[3+b], 8) + binary(east), -len(west))


def replay(a, n, b, *, flip=False, east="", backend="auto"):
    x = board(a, n, b, east, backend)
    source = (39*a+8, -18*a-1)
    target = (39*n, -18*n-1)
    probes = [(0, 7, 1), (39*a, 7-18*a, 1), (39*a+7, -18*a, 1),
              (*source, 1), (*target, 9)]
    _, values = sample(x, probes, backend, flip=source if flip else None)
    if list(values) != [str(b), str(b), str(1-b), str(b),
                        str(b ^ flip) + bits(PACKETS[2], 8)]:
        raise AssertionError((a, n, b, flip, values))
    return source, target, values[-1]


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("source", type=int, nargs="?", default=418)
    p.add_argument("target", type=int, nargs="?", default=1835)
    args = p.parse_args()
    for value in (0, 1):
        for edit in (False, True):
            print(value, "flip" if edit else "ordinary", *replay(
                args.source, args.target, value, flip=edit))
