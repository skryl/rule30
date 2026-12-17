"""Exact westbound reach of a copied 0110 on a literal blank background."""
from dataclasses import dataclass

from research.compass.tally.compass_tally import evolve
from research.double_relay_bobbin_track.latch_duo_east.double_relay_bobbin_track_latch_duo_east import windows
from research.double_relay_bobbin_track.latch_duo_east_wire.double_relay_bobbin_track_latch_duo_east_wire import Wire


@dataclass(frozen=True)
class Reach:
    delay: int
    departure: int
    gap: int
    packet: int
    editable: int


def limits(depth, age):
    """Return the last usable distance for a 0110 and for a raw wire."""
    gap = depth-2*age-1
    if age < 2 or gap < 1:
        raise ValueError("need a copied leading edge with a preceding zero")
    return (gap-1)//2, gap//2


def check(x, k, distance):
    """Run a clipped pair of cones, toggling only the first high at launch.

    In the right-moving frame a physical step west decreases k by two.
    """
    if distance < 0 or k < 2*distance+1:
        raise ValueError("insufficient cone")
    y = x ^ (1 << k)
    packet, editable = True, True
    for _ in range(distance+1):
        packet &= (x >> (k-1)) & 15 == 6
        editable &= (x >> k) & 1 == 1 and (y >> k) & 1 == 0
        x, y = evolve(x, 1), evolve(y, 1)
        k -= 2
    return packet, editable


def replay(order, odd, age=3):
    """Exercise the geometry with one live seed and a unit strobe."""
    if order < 0 or odd < 1 or odd % 2 == 0:
        raise ValueError("expected nonnegative order and a positive odd factor")
    span = 1 << order
    delay = span*odd
    width = 2*order+32
    while True:
        seed = 1 << width
        delta = seed ^ evolve(seed, span)
        if delta and delta.bit_length() > 3:
            break
        width *= 2
    depth = width+1-delta.bit_length()
    packet, editable = limits(depth, age)
    x = evolve(seed, delay+age)
    center = width-2*age
    gap = depth-2*age-1
    if (x >> (width-depth)) & ((1 << (gap+2))-1) != 1+(1 << (gap+1)):
        raise AssertionError("wrong nearest western high")
    for j in {packet, packet+1, editable, editable+1}:
        if check(x, center, j) != (j <= packet, j <= editable):
            raise AssertionError("wrong reach")
    return Reach(delay, delay-age, gap, packet, editable)


def obstruction(commands=1050, retries=3):
    """Return the odd parts of the exact, compressed phase-two delays."""
    for c in windows("001", "0"*11, commands):
        if c.head != "1" or c.tick % 7 != 2:
            continue
        wire = Wire(c.unit, c.tick, 1)
        # The width exceeds the bit length of C for this fixture, so
        # C+7*retry = 2^width * (coefficient+7*n).
        if wire.base.low != (wire.tick-1)//(4*wire.unit):
            raise AssertionError("unexpected high quotient")
        for n in range(retries):
            multiplier = wire.base.coefficient+7*n
            odd = multiplier//(multiplier & -multiplier)
            if (wire.tick-1-2*c.unit) % 7 != 6 or odd < 3:
                raise AssertionError("dyadic phase-two delay")
            yield c.index, n, odd


if __name__ == "__main__":
    for order in (6, 7, 12, 16):
        for odd in (1, 3):
            print(order, odd, replay(order, odd))
    print("phase-two retries", [x for x in obstruction() if x[0] >= 650][:12])
