"""Raw Heddle entry checks and the direct moving-ray speed envelope."""
from dataclasses import dataclass

from research.double_relay_bobbin_track.heddle.double_relay_bobbin_track_heddle import install
from research.flare.first.flare_first import bit
from research.general.rule30.rule30 import binary


PAD = (1, 2, 2, 2, 2, 3, 1, 6, 3, 4, 7)


def edge(d, j):
    if d < 0 or j >= 0:
        raise ValueError("expected a nonnegative tick and a negative site")
    return bit(99+j+39*d) if j < -3 else PAD[d % 11] >> (j+3) & 1


def witness(d):
    """Rightmost discrepancy among eight negative sites with pure comparison."""
    if d <= 0:
        raise ValueError("expected a positive time shift")
    return max(j for j in range(-8, 0) if j-d < -3 and edge(d, j) != bit(99+j-d))


def packed():
    return sum((8+witness(d)) << (3*(d-1)) for d in range(1, 144))


def body(w):
    u = 0
    for b in reversed(binary(w)):
        u = 8*u+4+2*int(b)
    return u


def actual_taps(x, count, period=1):
    """Find the rightmost change on each dyadic frame from a ready row."""
    if x.right != "0" or count < 0 or period <= 0:
        raise ValueError("a blank east and a positive stride are required")
    if not count:
        return ()
    west = -8-(period << (count-1))
    east = x.start+len(x.data)
    y = sum(x[j] << (j-west) for j in range(west, east))
    z = y
    t = 0
    taps = []
    for r in range(count):
        d = period << r
        while t < d:
            z ^= (z >> 1) | (z >> 2)
            t += 1
        delta = y ^ z
        tap = west+delta.bit_length()-1
        if tap < witness(d)-d or taps and tap >= taps[-1]:
            raise AssertionError((r, tap, d))
        taps.append(tap)
    return tuple(taps)


@dataclass(frozen=True)
class Entry:
    index: int
    tick: int
    head: int
    payload: tuple
    slowest: int


def survey(w, ranks, east="", period=1):
    """Inspect the same queue word at several legal launch ages on one orbit.

    These are geometry tests. No appendants are applied between launches.
    """
    if not w or ranks <= 0:
        raise ValueError("expected a nonempty tape and a positive rank count")
    ages = body(w)+1
    rays = actual_taps(install(east), 3*(ranks-1+len(w)), period)
    data = []
    for k in range(ranks):
        j = 3*k
        t = (period << j)*ages
        payload = tuple(t+rays[j+3*i+1] for i in range(len(w)))
        slowest = t+rays[j+3*len(w)-1]
        if (slowest+8 < period << j or 5*(payload[0]+8) < 3*t
                or 2*(min(payload)+8) < t+(period << j)):
            raise AssertionError((j, t, payload, slowest))
        data.append(Entry(k, t, payload[0], payload, slowest))
    return tuple(data)


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="0")
    parser.add_argument("--ranks", type=int, default=5)
    parser.add_argument("--east", default="")
    parser.add_argument("--stride", type=int, default=1)
    parser.add_argument("--table", action="store_true")
    args = parser.parse_args()
    if args.table:
        print(hex(packed()))
    for item in survey(args.word, args.ranks, args.east, args.stride):
        print(item)
