"""Replay a 272-tick stationary Rule 30 controller.

All row words are low site first. The three optional replacements run
in separate diagnostic copies, outside the ordinary recurrence.
"""

from __future__ import annotations

import argparse

CONTROL = 0x7E017FFF5
PREDICTION = 0x1F000000
SENSOR = 0x4FC51F84
BODY = 0x3204
STATE_ONE = 0x278710
MASK36 = (1 << 36) - 1
MARK = SENSOR >> 8
PERIOD = 272


def evolve(x: int, ticks: int) -> int:
    """An update in coordinates moving one site right at each tick."""
    for _ in range(ticks):
        x ^= (x >> 1) | (x >> 2)
    return x


def drive(x: int, control: int, ticks: int) -> int:
    """Same local rule on a fixed half-row, with known left neighbors."""
    for _ in range(ticks):
        x = ((x << 1) | (control & 1)) ^ (x | (x >> 1))
        control >>= 1
    return x


def bits(x: int, width: int) -> list[int]:
    return [(x >> j) & 1 for j in reversed(range(width))]


def inverse(y: list[int], center: int, right: int) -> list[int]:
    result = []
    for bit in y:
        center, right = bit ^ (center | right), center
        result.append(center)
    return result


def commands(y: list[int], n: int, control: int, prediction: int) -> list[int]:
    for i in reversed(range(n)):
        c, r = (control >> i) & 1, (prediction >> i) & 1
        y = [c] + inverse(y, c, r)
    return y


def rewind(y: list[int], boundary: int, ticks: int) -> list[int]:
    for i in reversed(range(ticks)):
        edge = evolve(boundary, i)
        y = inverse(y, edge & 1, (edge >> 1) & 1)
    return y


def controller(rounds: int) -> tuple[int, int]:
    """Construct enough sites to simulate the entire run and alarm."""
    field = [1]
    for _ in range(rounds + 1):
        for _ in range(21):
            field = commands(field[1:], 10, 509, 0)
        field = bits(BODY, 14) + rewind(field, BODY | (STATE_ONE << 14), 17)
        field = bits(SENSOR, 34) + rewind(field, SENSOR, 10)
        field = commands(field, 35, CONTROL, PREDICTION)
    width = PERIOD * (rounds + 1)
    assert len(field) == width + 1
    return sum(bit << (width - 1 - i) for i, bit in enumerate(field[:width])), width


def from_sample(x: int) -> int:
    """The word recurrence proved in Rule30.Quad.Compact.AtRead.finish."""
    x = evolve(SENSOR | (x << 34), 10)
    x = evolve(BODY | (x << 14), 17)
    for _ in range(21):
        x = drive(x, 509, 10) >> 1
    return x


def cycle(x: int) -> int:
    return from_sample(drive(x, CONTROL, 35))


def carrier(x: int, old: int) -> bool:
    return (x & 8191) == 4521 if old else (x & 15) in (3, 5, 13)


def fresh_read(x: int, old: int, data: int) -> int:
    y = (x & ~((1 << 25) | 4)) | ((1 - old) << 2) | (data << 25)
    assert carrier(y, old)
    return drive(y, CONTROL, 35) & 1


def demonstrate() -> None:
    first = 4521 | (132 << 13)
    assert first >> 21 == 0
    at_read = drive(first, CONTROL, 35)
    assert at_read & 1 == 0
    for changed, expected in enumerate((0xA96F6D1A9, 0xBACF6D1A9)):
        x = from_sample(at_read ^ changed)
        for _ in range(3):
            x = cycle(x)
        assert x & MASK36 == expected
        assert (x & 8191) == 4521
        assert ((x >> 25) & 1) == 1 - changed
        for old in (0, 1):
            for data in (0, 1):
                assert fresh_read(x, old, data) == old & data


def replay(rounds: int, data: int, old: int) -> None:
    x = (4521 + 4 * (1 - old)) | (data << 13)
    print("round   tick   sites 1..36   old  site 26  sample  return")
    prefix, width = controller(rounds)
    row = prefix | (x << width)
    for k in range(rounds):
        assert carrier(x, old)
        sample = drive(x, CONTROL, 35) & 1
        print(f"{k:5} {k*PERIOD+35:6}  {x & MASK36:#011x}    {old}      "
              f"{(x >> 25) & 1}        {sample}       {1-sample}")
        # Continue a single packed row. The moving origin advances
        # once per tick, including between consecutive alarm checks.
        for t in range(PERIOD):
            word = (row >> (width - 26)) & ((1 << 27) - 1)
            assert (word == (MARK | (1 << 26))) == (t == 35 and bool(sample))
            if t == 35:
                assert ((row >> width) & 1) == sample
            if 64 <= t <= 264 and (t - 64) % 10 == 0:
                index = width - 21 + (t - 64) // 10
                assert ((row >> index) & 1) == 1 - sample
            row = evolve(row, 1)
            width -= 1
        result = row >> width
        assert result == cycle(x)
        assert result.bit_length() == x.bit_length() + PERIOD
        x, old = result, 1 - sample


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rounds", type=int, default=8)
    parser.add_argument("--data", type=int, default=132)
    parser.add_argument("--old", type=int, choices=(0, 1), default=1)
    args = parser.parse_args()
    if args.rounds < 0 or args.data < 0:
        parser.error("rounds and data must be nonnegative")
    demonstrate()
    replay(args.rounds, args.data, args.old)
