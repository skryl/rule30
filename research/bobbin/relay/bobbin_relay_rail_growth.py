"""Two distinct tests of conditional growth on fixed periodic exteriors.

The first uses the accelerated ordinary Rule 30 runner. Decoding the
count and marker separately uses vertical inverse scans. The second
sweeps the initial row with parallel scan masks to evaluate observations
whose actual forward dates are exponential in the cut position.
"""

import argparse
from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay_rail_count import load
from research.bobbin.relay.bobbin_relay_rail_fifteen import iterate, masks
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


PULSE = "020212121210212"
MARK = "22210221020200"
HEADER = (0x762290b89c9, 0x762390b89c9)
START = 0x7422412621
BODY = 0x3CBDDBEE1DF
WAVE = int(
    "74224126204d4ca267ca4f503117c2a2e3fe53b4b11a6da3dd9e407aea6f0614971a81bfa633bf"
    "1feb87cbddbee1dfc2c35da135b4b00ef13d5d9e49b08b8f06145e4469bfa5961901eb710580526", 16)
BOOT = (0x1DC9190BD9, 0x1DC9990BD9)
PLATE = int(
    "1b3c9361171e0c28bc88d37f4b2c3203d6e20b00a4c3b061525c7fca7696204d7f4b1469b68f767926"
    "c22e3b06145e4469b68f76797bb7dc3b06161aed09a9944cf9407aea6f0615171d0890498a34d7f4b"
    "1469b68f7679407ab6cf2f76fb8760c292e3b0615171df", 16)


def tile(length: int) -> int:
    """A 42-cell transfer preceded by the last length trits of two pulses."""
    return load((PULSE*2)[30-length:], BODY) % (1 << 42)


CONDITIONAL = PLATE | (tile(11) << 833) | (tile(13) << 875)
PLAIN = sum(tile(2*j) << (42*j) for j in range(15))
RETAIN = CONDITIONAL | (PLAIN << 917)


@dataclass(frozen=True)
class Value:
    count: int
    bit: int


def decode(planes: tuple[int, int], limit: int) -> Value:
    """Read the first departure from the pulse, checking the whole marker."""
    mismatch = 0
    for raw, template in zip(planes, masks(PULSE*(limit+1)), strict=True):
        mismatch |= raw ^ template
    pos = (mismatch & -mismatch).bit_length()-1
    if pos < 0 or pos > 15*limit or pos % 15:
        raise ValueError("missing pulse boundary")
    word = tuple((raw >> pos) & 32767 for raw in planes)
    for b, trit in enumerate(("2", "0")):
        if word == masks(MARK+trit):
            return Value(pos//15, b)
    raise ValueError("bad marker")


def sweep(start, x, width, depth):
    for start in iterate(start, x, width, depth):
        pass
    return start


def install(b: int) -> Row:
    """The run length is absent from both the 86-site patch and the tails."""
    return Row(f"{(START << 44) | HEADER[b]:086b}", -85, f"{WAVE:0630b}"[::-1])


def growth(b: int, rounds: int, backend="auto"):
    """Sample genuine ticks 0, 28, ... and decode each returned row."""
    if rounds < 0:
        raise ValueError("negative round count")
    windows = []
    for k in range(rounds+1):
        width = 44+42*k+672
        windows.append((28*k, 28*k-width+1, width))
    engine, samples = sample(install(b), windows, backend)
    values = []
    for k, row in enumerate(samples):
        data, n = int(row, 2), 44+42*k
        if (data >> n) != (START | (WAVE << 42)):
            raise ValueError("42-cell onset or next complete period damaged")
        planes = sweep((0, 0), data, n, 16+30*k)
        if planes[0] & 1:
            raise ValueError("missing cold carry")
        values.append(decode(tuple(a >> 1 for a in planes), 2*k))
    return engine, values


def divergent(b: int, rounds: int):
    """One 1547-cell period per transfer. Return count, bit and common probe."""
    if rounds < 0:
        raise ValueError("negative round count")
    depth = 15*(9*rounds+1)
    planes = sweep((0, 0), BOOT[b], 37, depth)
    values = []
    for j in range(rounds+1):
        if j:
            planes = sweep(planes, RETAIN, 1547, depth)
        values.append((decode(planes, 9*rounds), (planes[1] >> (120*j)) & 1))
    return values


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rounds", type=int, nargs="?", default=4)
    args = parser.parse_args()
    if args.rounds < 0:
        parser.error("rounds must be nonnegative")
    for b in (0, 1):
        engine, first = growth(b, args.rounds)
        second = divergent(b, args.rounds)
        print(f"input {b}, forward runner {engine}, profiles decoded by inverse scan")
        print("round | tick count bit | record count bit probe")
        for j, (v, (w, probe)) in enumerate(zip(first, second, strict=True)):
            print(f"{j:5} | {28*j:4} {v.count:5} {v.bit:3} | {j:6} {w.count:5} {w.bit:3} {probe:5}")


if __name__ == "__main__":
    main()
