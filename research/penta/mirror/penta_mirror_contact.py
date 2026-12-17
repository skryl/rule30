"""Check the last tick of an assisted admission, including both raw alternatives."""
from typing import NamedTuple

from research.penta_toll.station.penta_toll_station import PERIOD, program, western, bits, PACKETS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def ordinary(a, b, c):
    return a ^ (b | c)


def possibilities(left, center):
    """Every successor pair at (-1,0) with the two western cells fixed."""
    return {(ordinary(left, center, a), ordinary(center, a, b))
            for a in range(2) for b in range(2)}


class Contact(NamedTuple):
    backend: str
    tick: int
    west: tuple
    ordinary: tuple
    desired: tuple


def contact(bit=1, backend="auto"):
    cards = program(bit)
    west = western(cards, backend)
    row = Row(west+bits(PACKETS[0], 8), -len(west))
    t = 4*PERIOD
    # Turn zero's tap is low. No other possible high before turn four.
    mode, (early, launch, prev, actual) = sample(row, [
        (8, -1, 1), (PERIOD+8, -1, 1), (t-1, -2, 4), (t, -1, 2)
    ], backend)
    l, c, r, s = map(int, prev)
    raw = ordinary(l, c, r), ordinary(c, r, s)
    if early != "0" or raw != tuple(map(int, actual)):
        raise ArithmeticError("unexpected trajectory")
    return Contact(mode, t, (l, c), raw, (int(launch) | raw[0], raw[1]))


if __name__ == "__main__":
    for value in (0, 1):
        hit = contact(value)
        print(hit)
        print("possible", sorted(possibilities(*hit.west)))
