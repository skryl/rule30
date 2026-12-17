"""Decode a fast or slow westbound packet at first contact.

The receiver consumes nine physical cells on every tick. The formula
for flight time checks the result only, without driving the receiver.
"""
from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import EAST, WEST, WEST_TAIL, bits
from research.general.rule30.rule30 import Row, binary

SLOW = 0x306
LABELS = {45, 69, 96, 97, 226, 109, 14, 36, 253}
FAST_DATES = (12, 13, 14, 15, 18, 21, 22, 23, 24, 27, 28, 29, 35, 36, 39, 40, 41, 44, 49)
SLOW_DATES = (1, 6, 23, 24, 30, 31, 34, 35, 36)
CODES = {"fast": bits(WEST, 4), "slow": bits(SLOW, 11), "escape": bits(EAST, 32)}


def flight(mode, j):
    if mode not in CODES or j < {"slow": 1, "fast": 5, "escape": 11}[mode]:
        raise ValueError("unknown mode or station too close")
    if mode == "escape":
        return None
    if mode == "fast":
        q, r = divmod(j-5, 19)
        return 65*q+FAST_DATES[r]
    q, r = divmod(j-1, 9)
    return 38*q+SLOW_DATES[r]


def decode(reference, block):
    """Reference is site -137. Block is sites -1 through 6 in order."""
    if reference == block[1]:
        return None
    return "slow" if int(block[::-1], 2) in LABELS else "fast"


def receive(row, horizon, backend="auto"):
    requests = [(t, x, n) for t in range(horizon+1) for x, n in ((-137, 1), (-1, 8))]
    runner, values = sample(row, requests, backend)
    it = iter(values)
    for t, (ref, block) in enumerate(zip(it, it)):
        symbol = decode(ref, block)
        if symbol is not None:
            return runner, (symbol, t)
    return runner, None


def replay(mode, j, suffix="", backend="auto"):
    expected = flight(mode, j)
    row = Row(CODES[mode]+binary(suffix), j, WEST_TAIL)
    runner, output = receive(row, 5*j+64, backend)
    if output != (None if expected is None else (mode, expected)):
        raise AssertionError((mode, j, expected, output))
    return runner, output


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--distance", type=int, default=137)
    cli.add_argument("--suffix", default="")
    args = cli.parse_args()
    for mode in CODES:
        print(mode, replay(mode, args.distance, args.suffix))
