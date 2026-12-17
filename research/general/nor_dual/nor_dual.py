"""A physical NOR selector, a two-command update and a programmed gate.

The first 312 ticks of each stage execute the dual update. The next
312 ticks apply the supplied Boolean gate. Without --flip every row
after initialization follows solely from Rule 30.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.forward.overview.forward_gate import PACKETS, WIDTH, TICKS, SHIFT, command, program


class Stage(NamedTuple):
    tick: int
    site: int
    incoming: int
    a: int
    b: int
    y: int
    z: int
    right: int
    left: int
    carry: int
    result: int


def replay(instructions, initial=0, *, extra=0, flips=()):
    """Yield every two-packet stage including extra NOT stages.

    A change (k, leg) inverts one physical cell at zero-based stage k.
    Available legs are the two source answers a, b and the initial
    commands y, z. Any subset can be changed at every stage.
    """
    if initial not in (0, 1) or extra < 0:
        raise ValueError("expected a binary selector and nonnegative extra count")
    ops = [*instructions] + [(3, 0)] * extra
    changes = set(flips)
    if any(k not in range(len(ops)) or leg not in ("a", "b", "y", "z")
           for k, leg in changes):
        raise ValueError("expected a stage and one of a, b, y, z")
    code = "".join(PACKETS[command(*op)] + PACKETS[2] for op in reversed(ops))
    # At time t, packed offset i represents physical site i-len(code)+t.
    # No tick depends on a negative offset. The blank upper tail stays blank.
    row = int((code + f"{int(initial)}001")[::-1], 2)
    x = int(initial)
    for k, (gate, arg) in enumerate(ops):
        j = 2 * WIDTH * (len(ops) - k)
        keep = (1 << (j - WIDTH)) - 1
        unused = row & keep
        assert (row >> j) & 15 == 8 + x
        for dt in range(1, 2 * TICKS + 1):
            row ^= (row >> 1) | (row >> 2)
            if dt == 9:
                assert (row >> (j - 14)) & 7 == 1 + 2 * (1 - x)
            elif dt == 10:
                assert (row >> (j - 14)) & 1 == x
                row ^= ((k, "a") in changes) << (j - 14)
                a = (row >> (j - 14)) & 1
            elif dt == 36:
                assert (row >> (j - 55)) & 7 == 1 + 2 * (1 - a)
            elif dt == 37:
                assert (row >> (j - 55)) & 1 == a
                row ^= ((k, "b") in changes) << (j - 55)
                b = (row >> (j - 55)) & 1
            elif dt == 210:
                assert (row >> (j - 306)) & 1 == (row >> (j - 320)) & 1 == 0
                row ^= ((k, "y") in changes) << (j - 306)
                row ^= ((k, "z") in changes) << (j - 320)
                y = (row >> (j - 306)) & 1
                z = (row >> (j - 320)) & 1
            elif dt == 215:
                right = (row >> (j - 306)) & 1
                left = (row >> (j - 320)) & 1
                assert (row >> (j - 307)) & 7 == 1 + 2 * (y ^ (1 - b))
                assert (row >> (j - 321)) & 7 == 1 + 2 * (z ^ b)
            elif dt == 216:
                assert (row >> (j - 307)) & 1 == 1 - right
                assert (row >> (j - 321)) & 1 == 1 - left
            elif dt == TICKS:
                carry = (row >> (j - WIDTH)) & 1
                assert carry == b & (1 - z)
                assert (row >> (j - WIDTH)) & 15 == 8 + carry
                assert row & keep == unused
        result = (row >> (j - 2 * WIDTH)) & 1
        assert (row >> (j - 2 * WIDTH)) & 15 == 8 + result
        assert result == (gate >> (2 * carry + arg)) & 1
        assert (row ^ unused) & (keep >> WIDTH) == 0
        yield Stage(2 * TICKS * k, 2 * SHIFT * k, x, a, b, y, z,
                    right, left, carry, result)
        x = result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", help="one bit per programmed gate, default NAND")
    parser.add_argument("--gates", help="one hexadecimal truth table per gate")
    parser.add_argument("--initial", type=int, choices=(0, 1), default=0)
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--flip", nargs=2, action="append", default=[], metavar=("K", "LEG"))
    args = parser.parse_args()
    ops = program(args.data, args.gates)
    flips = [(int(k), leg) for k, leg in args.flip]
    print(" tick    site   x  a  b   yz   new   carry   next")
    for s in replay(ops, args.initial, extra=args.extra, flips=flips):
        print(f"{s.tick:5} {s.site:7} {s.incoming:3} {s.a:2} {s.b:2}   "
              f"{s.y}{s.z}    {s.right}{s.left} {s.carry:7} {s.result:6}")


if __name__ == "__main__":
    main()
