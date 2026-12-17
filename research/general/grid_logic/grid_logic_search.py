"""Find candidate two-link programs directly from the diagonal recurrence.

This small Python version searches a specified interval of 39-bit words.
It is suitable for inspecting candidates. Use grid_logic --check to replay
the full certificate with ordinary time steps.
"""

import argparse
from functools import cache

from research.general.grid_wire import grid_wire as g


# One 64-bit block for the first 64 ticks of each of the sixteen assignments.
WORD = (1 << 64) - 1
REPEAT = sum(1 << (64 * i) for i in range(16))
FULL = REPEAT * WORD
UPPER = {s: REPEAT * (WORD ^ ((1 << s) - 1)) for s in (1, 2, 4, 8, 16, 32)}


def ray(a, b, start):
    """Compute all sixteen rays one site to the west of a and b."""
    p = ((a | b) << 1) & UPPER[1]
    for shift, keep in UPPER.items():
        p ^= (p << shift) & keep
    return p ^ start


@cache
def initial():
    """The easternmost cell in any required cone is site 3 + 51."""
    a = b = 0
    rows = [g.packet(0, f"{s:04b}"[::-1][:3], str(s >> 3)) for s in range(16)]
    for j in range(54, -10, -1):
        start = sum((WORD * x(j)) << (64 * s) for s, x in enumerate(rows))
        a, b = ray(a, b, start), a
    return a, b


def evaluate(code):
    """Bit zero of code toggles site -10. The common spacer stays low."""
    if not 0 <= code < 1 << 39:
        raise ValueError("expected a 39-bit word")
    a, b = initial()
    for k in range(39):
        digit = int((10 + k) % 7 == 0) ^ ((code >> k) & 1)
        a, b, c = ray(a, b, digit * FULL), a, b
    # Rays a, b, c arrive at sites 1, 2, 3 at tick 49.
    if ((b | c) >> 49) & REPEAT != REPEAT:
        return None
    spacer = ray(a, b, 0)
    if ((spacer | a) >> 51) & REPEAT != REPEAT:
        return None
    return sum(((a >> (64 * s + 49)) & 1) << s for s in range(16))


def search(start, count):
    """Yield every successful word and its truth table in the interval."""
    if start < 0 or count < 0 or start + count > 1 << 39:
        raise ValueError("search interval outside the program space")
    for code in range(start, start + count):
        key = evaluate(code)
        if key is not None:
            yield code, key


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--start", type=lambda n: int(n, 0), default=0)
    parser.add_argument("--count", type=int, default=8192)
    args = parser.parse_args()
    for code, key in search(args.start, args.count):
        print(f"Truth table 0x{key:04x} from " + f"{code:039b}"[::-1] + "1")


if __name__ == "__main__":
    main()
