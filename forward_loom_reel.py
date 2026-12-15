"""Ordinary Rule 30 replay of a clock-strip FIFO with fixed read heads.

A bit at coordinate i occupies packed digit i-lo. Input letters and
end flags are set only once. An optional diagnostic flips one cell
at a specified read time to test transmission to later ports.
"""
from argparse import ArgumentParser

TILE = 26
PERIOD = 442
CLOCK = (0x13DEE0B, 0x33DEE0B)
KEY = 0b0001011  # spatial order from left to right is 1101000
FIELDS = {".": (0, 0), "#": (0, 1), "0": (1, 0), "1": (1, 1)}
PATTERNS = {a | (CLOCK[b] << 1) | (KEY << 27): name
            for name, (a, b) in FIELDS.items()}


def record(bits, i):
    if i == len(bits):
        return "#"
    if 0 <= i < len(bits):
        return bits[i]
    return "."


def label(bits, j, extra=None):
    """Tile j ends at site 26*j, inclusive."""
    k, lane = divmod(j, 17)
    if lane == 6:
        return 1
    if lane == 12:
        return 0
    if lane == 0:
        return FIELDS[record(bits, -k)][1]
    if lane == 16:
        return FIELDS[record(bits, -k-1)][0]
    return 0 if extra is None else int(bool(extra(j)))


def packed(bits, lo, hi, extra=None):
    """Initial row over an inclusive interval. No time evolution here."""
    if lo > hi or any(b not in "01" for b in bits):
        raise ValueError("invalid input or interval")
    first = (lo+25)//TILE
    last = (hi+25)//TILE
    x = 0
    for j in range(last, first-1, -1):
        x = (x << TILE) | CLOCK[label(bits, j, extra)]
    return (x >> (lo+25-TILE*first)) & ((1 << (hi-lo+1))-1)


def replay(bits, ports=(0,), extra=None, flip=None):
    """Inspect every tick through one blank slot past the last end.

    ports are nonnegative station indexes. flip, if present, complements
    a data bit at station 0 just before reading the specified record.
    """
    if not ports or min(ports) < 0:
        raise ValueError("need nonnegative ports")
    if flip is not None and not (0 <= flip < len(bits)):
        raise ValueError("need a data record to edit")
    ticks = PERIOD*(len(bits)+max(ports)+1)
    lo = -26-ticks
    hi = max(ports)*PERIOD+7+ticks
    x = packed(bits, lo, hi, extra)
    mask = (1 << (hi-lo+1))-1
    out = []
    for t in range(ticks+1):
        k, phase = divmod(t, PERIOD)
        if not phase and k == flip:
            x ^= 1 << -lo
        for j in ports:
            p = PERIOD*j-lo
            if (((x >> (p+1)) & 127) == KEY) != (phase == 0):
                raise AssertionError(("key", t, j))
            if phase:
                continue
            observed = PATTERNS.get((x >> (p-26)) & ((1 << 34)-1))
            want = record(bits, k-j)
            if k-j == flip:
                want = str(1-int(want))
            if observed != want:
                raise AssertionError(("record", t, j, observed, want))
            out.append((t, j, observed))
        x = ((x << 1) ^ (x | (x >> 1))) & mask
    return out


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="10110")
    parser.add_argument("--stations", type=int, default=1)
    parser.add_argument("--flip", type=int)
    args = parser.parse_args()
    for t, j, symbol in replay(args.bits, tuple(range(args.stations)), flip=args.flip):
        print(f"tick {t:6d}  station {j:3d}  {symbol}")
