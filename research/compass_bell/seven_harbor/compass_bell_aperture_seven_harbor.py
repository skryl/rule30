"""An every-tick stationary Rule 30 observer for the Well control bit."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

CLOCK = "010111111111111"
WORD = "001011"
PERIOD = 2145


class Trace(NamedTuple):
    reports: tuple[int, ...]
    probes: tuple[int, ...]


@lru_cache(maxsize=1)
def columns():
    """Site 0, then its western inverse columns. Time zero is bit zero."""
    a, b = int(CLOCK[::-1], 2), 0
    seen = {}
    while (a, b) not in seen:
        seen[a, b] = len(seen)
        a, b = ((a >> 1) | ((a & 1) << 14)) ^ (a | b), a
    assert seen[a, b] == 5 and len(seen) == 5 + PERIOD
    return tuple(u for u, _ in seen)


def western(length):
    cols = columns()
    return tuple(cols[i if i < 5 else 5 + (i-5) % PERIOD] & 1 for i in range(length))


def rewind(row, command):
    """Site 0 first. Recover the preceding row from left permutivity."""
    a, b = command, 0
    result = []
    for x in row:
        result.append(a)
        a, b = x ^ (a | b), a
    return tuple(result)


def before(n, bit, length):
    row = western(length)
    for c in (1,)*8 + (bit,) + (1,)*n:
        row = rewind(row, c)
    return row


def encode(n, bit):
    """Return the start site and written word, including both endpoints."""
    d = 286*(n+9) + 4
    left = before(n, bit, d+1)
    return -d, left[::-1] + tuple(i % 2 for i in range(21+n))


def replay(edits, bit=1, delay=0):
    """Run the exact Rule 30 cone, checking the detector before every edit."""
    if bit not in (0, 1) or delay < 0 or set(edits) - set("01"):
        raise ValueError("Use a binary input, nonnegative delay and binary edits.")
    base = delay + 9
    horizon = base + 15*len(edits)
    radius = horizon + 3
    left = before(delay, bit, radius+1)
    right = tuple(i % 2 for i in range(21+delay))
    x = int("".join(map(str, right[::-1] + left)), 2)
    target = int(WORD[::-1], 2)
    alarms, values = [], []
    for t in range(horizon):
        if (x >> (radius-2)) & 63 == target:
            alarms.append(t)
        if t >= base and (t-base) % 15 == 13:
            values.append((x >> (radius+3)) & 1)
            x ^= int(edits[(t-base)//15]) << (radius+3)
        x = (x << 1) ^ (x | (x >> 1))
    return Trace(tuple(alarms), tuple(values))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("edits", help="one bit per visit, all zeros for normal evolution")
    parser.add_argument("--delay", type=int, default=0)
    parser.add_argument("--bit", type=int, default=1, choices=(0, 1))
    args = parser.parse_args()
    reports, probes = replay(args.edits, args.bit, args.delay)
    print("probe values", "".join(map(str, probes)))
    print("detector ticks", *reports)


if __name__ == "__main__":
    main()
