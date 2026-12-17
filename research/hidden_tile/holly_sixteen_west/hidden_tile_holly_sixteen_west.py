"""Run the moving sixteen-phase spin on an explicit common periodic exterior."""

from argparse import ArgumentParser
from functools import lru_cache

from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import LIVE, PHASES, SPIN, TAPS, WIDTHS, evolve, word
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

WEST = 696
PERIOD = 59859


@lru_cache(maxsize=1)
def western_bits():
    """Generate sites −1, −2, … using the 32 known sites to their east."""
    mask = (1 << 32) - 1
    near = (SPIN | (PHASES[0] << 23)) & mask
    bits = list(word(SPIN, 23)[::-1])
    while len(bits) < WEST+PERIOD+32:
        # The desired output lies 23 cells east of the new input site
        # in the right-moving frame. Its offset in 'near' is 22.
        b = ((near >> 22) ^ evolve(near << 1, 16)) & 1
        bits.append(str(b))
        near = ((near << 1) | b) & mask
    if bits[WEST:WEST+32] != bits[WEST+PERIOD:]:
        raise AssertionError("period does not close")
    return "".join(bits)


def board(i):
    if i not in range(16):
        raise ValueError("expected a phase from 0 to 15")
    bits = western_bits()
    return Row(bits[:WEST][::-1] + word(PHASES[i], 38), -WEST,
               left=bits[WEST:WEST+PERIOD], right="0")


def replay(i, steps=128, *, backend="auto"):
    if steps < 1:
        raise ValueError("expected a positive number of spins")
    row = board(i)
    windows, expected = [], []
    for k in range(steps+1):
        j = (i+k) % 16
        windows.append((16*k, -7*k, WIDTHS[j]))
        expected.append(word(PHASES[j], WIDTHS[j]))
        if k != steps:
            windows.extend((16*k+10, -7*k+a, 1) for a in TAPS)
            expected.extend(word(LIVE[j], 4))
    actual, seen = sample(row, windows, backend)
    for p, (v, w) in enumerate(zip(seen, expected, strict=True)):
        if v != w:
            raise AssertionError((windows[p], v, w))
    return actual, int(seen[-1][::-1], 2)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--phase", type=int, default=0)
    parser.add_argument("--steps", type=int, default=2800)
    args = parser.parse_args()
    try:
        actual, code = replay(args.phase, args.steps)
    except ValueError as exc:
        parser.error(str(exc))
    print("The finite patch uses", WEST+38, "cells and the western period uses", PERIOD)
    print(args.steps, "spins verified through tick", 16*args.steps)
    print("Final code", code, "starts at", -7*args.steps)
    print(actual)


if __name__ == "__main__":
    main()
