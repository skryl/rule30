"""Two preloaded command bits per NAND, in one literal Rule 30 orbit."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.forward.overview.forward_gate import A, B

WORDS = (
    "ABAAAABABBAAAAABBBAABAAAAAABB",
    "ABAAAABABBAAAAABAABAABBAAAABB",
    "AABAAABAAAAABBABBBAABAAAAAABB",
    "AABAAABAAAAABBABAABAABBAAAABB",
)
PACKETS = tuple("".join(A if c == "A" else B for c in word) for word in WORDS)
WIDTH, TICKS, SHIFT = 466, 312, -154


class Stage(NamedTuple):
    tick: int
    site: int
    incoming: int
    a: int
    b: int
    y: int
    z: int
    left: int
    right: int
    result: int


def replay(pairs, initial=0, *, extra=0, flips=()):
    """Execute pairs in order, then extra repetitions of the 10 pair.

    A diagnostic change at (k, 'a') or (k, 'b') inverts the named NOR
    answer at zero-based stage k. All pair data are present at tick zero.
    """
    if initial not in (0, 1) or extra < 0:
        raise ValueError("expected a binary selector and nonnegative extra count")
    ops = [*pairs] + ["10"] * extra
    if any(c not in {"00", "01", "10", "11"} for c in ops):
        raise ValueError("expected pairs such as 01")
    changes = set(flips)
    if any(k not in range(len(ops)) or leg not in ("a", "b") for k, leg in changes):
        raise ValueError("expected a stage and a or b")
    code = "".join(PACKETS[int(c, 2)] for c in reversed(ops))
    # Packed offset i at time t is physical site i-len(code)+t. All
    # samples are independent of the omitted tail below packed offset zero.
    row = int((code + f"{int(initial)}001")[::-1], 2)
    x = int(initial)
    for k, pair in enumerate(ops):
        j = WIDTH * (len(ops) - k)
        keep = (1 << (j - WIDTH)) - 1
        unused = row & keep
        assert (row >> j) & 15 == 8 + x
        for dt in range(1, TICKS + 1):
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
            elif dt == 155:
                y = (row >> (j - 251)) & 1
                z = (row >> (j - 224)) & 1
                assert f"{y}{z}" == pair
            elif dt == 160:
                left = (row >> (j - 251)) & 1
                right = (row >> (j - 224)) & 1
                assert (row >> (j - 252)) & 7 == 1 + 2 * (y ^ (1 - b))
                assert (row >> (j - 225)) & 7 == 1 + 2 * (z ^ b)
            elif dt == 161:
                assert (row >> (j - 252)) & 1 == 1 - left
                assert (row >> (j - 225)) & 1 == 1 - right
        result = (row >> (j - WIDTH)) & 1
        assert (row >> (j - WIDTH)) & 15 == 8 + result
        assert result == 1 - (b & y)
        assert row & keep == unused
        yield Stage(TICKS * k, SHIFT * k, x, a, b, y, z, left, right, result)
        x = result


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pairs", nargs="*", help="list of bit pairs in execution order")
    parser.add_argument("--initial", type=int, choices=(0, 1), default=0)
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--flip", nargs=2, action="append", default=[], metavar=("K", "a|b"))
    args = parser.parse_args()
    flips = [(int(k), leg) for k, leg in args.flip]
    print(" tick    site   x  a  b   yz   new   next")
    for s in replay(args.pairs, args.initial, extra=args.extra, flips=flips):
        print(f"{s.tick:5} {s.site:7} {s.incoming:3} {s.a:2} {s.b:2}   "
              f"{s.y}{s.z}    {s.left}{s.right} {s.result:6}")


if __name__ == "__main__":
    main()
