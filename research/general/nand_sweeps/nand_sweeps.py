"""Check repeated writes to the same Rule 30 storage rays.

The replay evaluates the compact layout. The enormous recurrence
gaps are skipped using the right-suffix period proved in Lean.
Optional intervention columns use separate local copies per site.
The simultaneous version and its full-vector tests are in Lean.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.nand_pair.nand_pair import PACKETS, TICKS, WIDTH


class Visit(NamedTuple):
    index: int
    stage: int
    address: int
    old: int
    first: int
    control: int
    second: int
    copy: int
    third: int
    test_input: int
    test_control: int
    test_second: int


def _check(*words):
    if not words[0] or any(len(w) != len(words[0]) or set(w) - {"0", "1"} for w in words):
        raise ValueError("expected nonempty binary strings of equal length")


def encode(data, first, second):
    """Map independent data and two XOR masks to three packets per slot."""
    _check(data, first, second)
    return tuple(pair for y, a, b in zip(data, first, second)
                 for pair in (a + "0", y + str(1 - int(b)), "00"))


def _advance(row, ticks):
    for _ in range(ticks):
        row ^= (row >> 1) | (row >> 2)
    return row


def _put(row, pos, value):
    return (row & ~(1 << pos)) | (value << pos)


def _test_pair(row, p):
    """With selector and old right command zero, alter both first outputs."""
    for u in (0, 1):
        for v in (0, 1):
            changed = _put(_put(row, p, u), p + 27, v)
            read = _advance(changed, 19)
            assert (read >> p) & 7 == (1 - u) + 2 * v
            assert (_advance(read, 1) >> p) & 1 == (1 - u) ^ v


def replay(data, first, second, *, replace=None, controls=None):
    """Yield observations indexed by storage slot.

    replace selects the first output used in the diagnostic copy.
    controls selects the raw donor 14 ticks into its second sweep.
    Without these options the diagnostic equals the ordinary run.
    """
    ops = encode(data, first, second)
    _check(data, *(w for w in (replace, controls) if w is not None))
    code = "".join(PACKETS[int(c, 2)] for c in reversed(ops))
    # Bit i is physical site i-len(code)+t. The blank upper tail
    # stays blank. No computed position depends on a negative offset.
    row = int((code + "1001")[::-1], 2)
    for k, (y, a, b) in enumerate(zip(map(int, data), map(int, first), map(int, second))):
        stage = 3 * k + 1
        j = len(code) - WIDTH * stage
        p = j - 251
        row = _advance(row, TICKS)
        assert (row >> j) & 15 == 8 + (1 - a)
        pre = _advance(row, 36)
        assert (pre >> (p + 196)) & 7 == 1 + 2 * a
        source = _advance(pre, 1)
        x = (source >> (p + 196)) & 1
        assert x == 1 - a
        old = _advance(source, 118)
        assert (old >> p) & 1 == y
        assert (old >> (p + 27)) & 1 == 1 - b
        written = _advance(old, 5)
        left = (written >> p) & 1
        right = (written >> (p + 27)) & 1
        assert (written >> (p - 1)) & 7 == 1 + 2 * (y ^ a)
        assert (written >> (p + 26)) & 7 == 1 + 2 * (a ^ b)
        if x == 0 and b == 1:
            _test_pair(written, p)
        # Returning this suffix after the complete first sweep gives
        # exactly this same window as input to the second sweep.
        donor = _advance(written, 14)
        assert (donor >> p) & 1 == 1 - left
        assert (donor >> (p + 3)) & 1 == b
        again = _advance(donor, 5)
        value = (again >> p) & 1
        copy = (again >> (p + 1)) & 1
        assert value == left ^ b
        assert copy == right
        assert (again >> (p + 2)) & 1 == x & b
        restored = _advance(again, 1)
        assert (restored >> p) & 1 == y
        # These local changes are evaluated on copies. The original
        # unedited row continues with the next two packets.
        u = left if replace is None else int(replace[k])
        c = b if controls is None else int(controls[k])
        changed = _advance(_put(written, p, u), 14)
        assert (changed >> p) & 1 == 1 - u
        assert (changed >> (p + 3)) & 1 == b
        new = _advance(_put(changed, p + 3, c), 5)
        assert (new >> p) & 1 == u ^ c
        yield Visit(k, stage, p - len(code), y, left, b, value, copy, y, u, c,
                    (new >> p) & 1)
        row = _advance(restored, 2 * TICKS - 180)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", help="initial data bits")
    parser.add_argument("first", help="first XOR mask")
    parser.add_argument("second", help="second XOR mask")
    parser.add_argument("--replace", help="diagnostic first writes")
    parser.add_argument("--controls", help="diagnostic second controls")
    args = parser.parse_args()
    print("slot  stage    ray   old   pass1   mask2   pass2   mask3   pass3   test1  ctrl  test2")
    for s in replay(args.data, args.first, args.second, replace=args.replace,
                    controls=args.controls):
        print(f"{s.index:4} {s.stage:6} {s.address:6} {s.old:5} {s.first:7} {s.control:7} "
              f"{s.second:7} {s.copy:7} {s.third:7} {s.test_input:7} "
              f"{s.test_control:5} {s.test_second:6}")


if __name__ == "__main__":
    main()
