"""Fixed receiver for a rank-selected Track contact from a false-half register."""

from argparse import ArgumentParser
from functools import lru_cache

from research.compass_growth.counter_race.compass_growth_counter_race import bit
from research.compass_growth.counter_race_feedback.compass_growth_counter_race_feedback import Inverse, pair_history
from research.moving_reel.gauge.moving_reel_gauge import boundary, encode as challenge
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary


@lru_cache(maxsize=1)
def locked():
    """The fixed challenge approaching a known upper marker."""
    check = challenge("")
    reference = Row(check.data + "01010100011", check.start, check.left,
                    "".join(str(bit(263+j)) for j in range(143)))
    # In the moving frame each diagonal sample at column j after t
    # ticks uses only initial cells [j, j+2t].
    x = sum(reference[j] << (j+138) for j in range(-138, 149))
    a = b = 0
    for t in range(143):
        a |= (x & 1) << t
        b |= (x >> 1 & 1) << t
        x ^= (x >> 1) | (x >> 2)
    return (a, b), check


def stream(register, site):
    """A single length digit and a single data bit per slot.

    The decoder does not compute a valuation or choose a stopping rank.
    """
    n = len(binary(register))
    if site < 0:
        raise ValueError("negative site")
    slots = []
    for i in range(max(1, n.bit_length())):
        j = site << (i+1)
        slots.append((register[j] if j < n else "0") if n >> i & 1 else ".")
    return "".join(slots)


def encode(slots, *, full=False):
    if set(slots) - set("01."):
        raise ValueError("expected '.', '0', or '1' in slot stream")
    lo = -40-4576*len(slots) if full else -600-143*len(slots)
    wall = bytes(bit(246+j) for j in range(lo, 6))
    data = bytearray(wall)
    for b in slots[::-1]:
        top = 16 if b == "1" else 6
        if b == "1":
            pair = tuple(x >> 314 for x in pair_history(457))
        elif b == "0":
            pair, check = locked()
        else:
            pair = boundary(143, 6)
        inv = Inverse(143, *pair)
        old = bytes(data)
        for j in range(top-145, lo-1, -1):
            k = j+143
            if k <= 5:
                final = old[k-lo]
            else:
                final = 42 >> (k-6) & 1
            data[j-lo] = inv.column(final)
        data[top-144-lo] = pair[0] & 1
        data[top-143-lo] = pair[1] & 1
        for j in range(top-142, 6):
            data[j-lo] = check[j] if b == "0" else wall[j-lo]
    left = "".join(str(bit(246+lo-j-1)) for j in range(143))
    right = "".join(str(bit(252+j)) for j in range(143))
    return Row(data.translate(bytes.maketrans(b"\x00\x01", b"01")).decode(), lo, left, right)


def replay(slots, backend="auto", *, full=False):
    row = encode(slots, full=full)
    stop = 143*len(slots)+163
    name, hit = first(row, "0011", stop, backend, site=-2)
    windows = [(143*j+d, i, 1) for j in range(len(slots))
               for d, i in ((0, 9), (132, 5), (132, 3))]
    data = sample(row, windows, backend)[1] if windows else []
    marker = False
    expected = None
    records = []
    for j, b in enumerate(slots):
        observed = "".join(data[3*j:3*j+3])
        if observed != f"{int(marker)}{int(b != '.')}{int(b == '1')}":
            raise AssertionError((slots, j, observed))
        records.append(observed)
        if b == "0" and not marker:
            expected = 143*j+163
            break
        marker |= b == "1"
    if hit != expected:
        raise AssertionError((slots, hit, expected))
    return name, hit, records


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--site", type=int, help="treat the word as a false-half Track register")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    slots = stream(args.word, args.site) if args.site is not None else args.word
    print(slots, replay(slots, args.backend, full=args.full))
