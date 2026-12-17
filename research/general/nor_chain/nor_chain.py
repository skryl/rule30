"""Read both NOR commands of a Rule 30 instruction and follow their answers.

Without --flip the initial condition is the only input. The left
background repeats the NOT packet and the right background is blank.
Every --flip names one answer to invert in a diagnostic copy.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.forward.overview.forward_gate import PACKETS, SHIFT, TICKS, WIDTH, command, program


class Stage(NamedTuple):
    tick: int
    site: int
    selector: int
    right: int
    a: int
    left: int
    b: int
    result: int


def replay(instructions, initial=0, *, extra=0, flips=()):
    """Yield one Stage per supplied instruction and extra NOT.

    Each entry in flips is (k, 'a') or (k, 'b'), with k zero-based.
    right and left are the two raw command values at their read ticks.
    a and b are the answers after any requested inversion.
    """
    if initial not in (0, 1) or extra < 0:
        raise ValueError("expected a binary selector and nonnegative extra count")
    ops = [*instructions] + [(3, 0)] * extra
    changes = set(flips)
    if any(k not in range(len(ops)) or part not in ("a", "b") for k, part in changes):
        raise ValueError("each change needs a valid stage and a or b")
    # Bit i at tick t is physical site i + t - len(code). No update
    # depends on a bit below zero. The right tail stays identically zero.
    code = "".join(PACKETS[command(*op)] for op in reversed(ops))
    row = int((code + f"{int(initial)}001")[::-1], 2)
    x = int(initial)
    for k, (gate, arg) in enumerate(ops):
        j = WIDTH * (len(ops) - k)
        assert (row >> j) & 15 == 8 + x
        assert (row >> (j - 13)) & 1 == 0
        assert (row >> (j - 54)) & 1 == 1
        keep = (1 << (j - WIDTH)) - 1
        unused = row & keep
        for dt in range(1, TICKS + 1):
            row ^= (row >> 1) | (row >> 2)
            if dt == 9:
                right = (row >> (j - 13)) & 1
                assert (row >> (j - 14)) & 7 == 1 + 2 * (1 - x)
            elif dt == 10:
                assert (row >> (j - 15)) & 7 == 6 * x
                if (k, "a") in changes:
                    row ^= 1 << (j - 14)
                a = (row >> (j - 14)) & 1
            elif dt == 11:
                assert (row >> (j - 15)) & 1 == a | x
            elif dt == 36:
                left = (row >> (j - 54)) & 1
                assert (row >> (j - 55)) & 7 == 1 + 2 * (1 - a)
            elif dt == 37:
                assert (row >> (j - 56)) & 7 == 2 * a + 4 * (1 - a)
                if (k, "b") in changes:
                    row ^= 1 << (j - 55)
                b = (row >> (j - 55)) & 1
            elif dt == 38:
                assert (row >> (j - 56)) & 1 == b | (1 - a)
        result = (row >> (j - WIDTH)) & 1
        assert (row >> (j - WIDTH)) & 15 == 8 + result
        assert result == (gate >> (2 * b + arg)) & 1
        assert row & keep == unused
        yield Stage(TICKS * k, SHIFT * k, x, right, a, left, b, result)
        x = result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", help="one bit per instruction, default gate NAND")
    parser.add_argument("--gates", help="one hexadecimal truth table per instruction")
    parser.add_argument("--initial", type=int, choices=(0, 1), default=0)
    parser.add_argument("--extra", type=int, default=0, help="additional NOT instructions")
    parser.add_argument("--flip", nargs=2, action="append", default=[], metavar=("K", "a|b"))
    args = parser.parse_args()
    ops = program(args.data, args.gates)
    flips = [(int(k), part) for k, part in args.flip]
    print(" tick    site   x  right   a   left   b   next")
    for s in replay(ops, args.initial, extra=args.extra, flips=flips):
        print(f"{s.tick:5} {s.site:7} {s.selector:3} {s.right:6} {s.a:3} "
              f"{s.left:6} {s.b:3} {s.result:6}")


if __name__ == "__main__":
    main()
