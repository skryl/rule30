"""An autonomous active-low OR receiver for one supplied Track pass."""

from argparse import ArgumentParser
from functools import lru_cache

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.compass_growth.counter_race_feedback.compass_growth_counter_race_feedback import Inverse, pair_history
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary


@lru_cache(maxsize=None)
def boundary(gap, upper):
    return tuple(sum(bit(246+j-gap+40*t) << t for t in range(gap)) for j in (upper-1, upper))


def encode(bits, *, full=False):
    n = len(binary(bits))
    lo = -4106-4576*n if full else -600-143*n
    data = bytearray(6-lo)
    for j in range(lo, 6):
        data[j-lo] = bit(246+j)

    def load(gap, top, pair, final):
        inv = Inverse(gap, *pair)
        for j in range(top-gap-2, lo-1, -1):
            data[j-lo] = inv.column(final(j+gap))
        data[top-gap-1-lo] = pair[0] & 1
        data[top-gap-lo] = pair[1] & 1
        for j in range(top-gap+1, 6):
            data[j-lo] = bit(246+j)

    def lead(j):
        if -106 <= j <= -2:
            return 0x15fd50eb7794178e267ebce75a9 >> (j+106) & 1
        return bit(246-39*7+j)

    def saved(j):
        return old[j-lo] if j <= -40 else bit(246+j)

    def written(j):
        return 42 >> (j-6) & 1 if j >= 6 else saved(j)

    load(125, 0, boundary(125, 0), lead)
    for b in bits[::-1]:
        old = bytes(data)
        if b == "0":
            load(143, 6, boundary(143, 6), saved)
        else:
            load(143, 16, tuple(x >> 314 for x in pair_history(457)), written)
    left = "".join(str(bit(246+lo-j-1)) for j in range(143))
    right = "".join(str(bit(252+j)) for j in range(143))
    return Row(data.translate(bytes.maketrans(b"\x00\x01", b"01")).decode(), lo, left, right)


def replay(bits, backend="auto", *, full=False):
    row = encode(bits, full=full)
    stop = 143*len(bits)+163
    name, hit = first(row, "0011", stop+143, backend, site=-2)
    windows = [(143*j+d, i, 1) for j in range(len(bits)+1)
               for d, i in ((0, 9), (132, 5))]
    data = sample(row, windows, backend)[1]
    active = 0
    for j, b in enumerate(bits+"1"):
        if data[2*j] != str(active) or data[2*j+1] != b:
            raise AssertionError((j, b, active, data))
        active |= int(b)
    if hit != (None if "1" in bits else stop):
        raise AssertionError((bits, hit, stop))
    return name, hit, "".join(data[::2])


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("--sweep", action="store_true", help="supply a true-half Track word")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--full", action="store_true", help="install the entire proven patch")
    args = parser.parse_args()
    incoming = binary(args.bits)[1::2] if args.sweep else args.bits
    print(replay(incoming, args.backend, full=args.full))
