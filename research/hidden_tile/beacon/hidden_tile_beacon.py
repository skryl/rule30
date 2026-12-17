"""Read a half-adder and a fixed alarm on ordinary Rule 30 rows."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

PERIOD = 0x1CA53F4
WINDOW = 15
MARK = int("1100110"[::-1], 2)
OFFSETS = range(0, 10, 2)


def sensor(window):
    """Only the lowest fifteen bits are used. Bit zero is site zero."""
    return any((window >> start) & 127 == MARK for start in OFFSETS)


def background(phase):
    x = PERIOD
    for _ in range(phase % 17):
        y = x | x << 26
        x = (y ^ ((y >> 1) | (y >> 2))) % 2**26
    return x


def seed(start, width, site, phase, alignment, mask):
    """Cut out a finite interval of the two-sided input. A bit of mask is a flip."""
    if width < 1 or mask < 0 or not start <= site < start + width:
        raise ValueError("invalid interval or disturbance")
    unit = background(phase)
    begin = (start - site + alignment) % 26
    count = (width + begin + 25) // 26
    row = (unit * ((2**(26 * count) - 1) // (2**26 - 1))) >> begin
    return (row ^ (mask << (site - start))) % 2**width


def hits(site, phase, alignment, mask, limit, edit=None):
    """Return the first report and the gate samples. Keep testing on every tick."""
    if limit < 13 or site < 53:
        raise ValueError("the gate needs site >= 53 and at least 13 ticks")
    # Both ends shrink by one at every update. Always retain the fixed
    # detector and the entire initial gate through the last observed row.
    left, right = -limit, site + 12 + limit
    width = right - left + 1
    bits = seed(left, width, site, phase, alignment, mask)
    first = None
    values = []
    for t in range(limit + 1):
        if edit and t == edit[0]:
            if not left <= edit[1] <= right:
                raise ValueError("edit outside simulated interval")
            bits ^= 1 << (edit[1] - left)
        if sensor(bits >> -left) and first is None:
            first = t
        if t in (8, 12, 13):
            values.append((bits >> (site + (12 if t == 13 else 8) - left)) & 1)
        bits ^= (bits >> 1) | (bits >> 2)
        left, right = left + 1, right - 1
    return first, tuple(values)


def deadline(site):
    """Bound on a guaranteed positive hit. Negative cases need a separate proof."""
    return (68 * site + 3418) // 10


@dataclass(frozen=True)
class Observed:
    a: int
    b: int
    xor: int
    carry: int
    nand: int
    first: int | None


def gate(site, a, b, *, alter_sum=False):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two bits")
    mask = a | (b << 6) | (b << 8) | (b << 10)
    change = (8, site + 8) if alter_sum else None
    limit = 8 + deadline(site + 3) if alter_sum else deadline(site)
    first, values = hits(site, 1, 25, mask, limit, change)
    return Observed(a, b, *values, first)


def after_wait(site, b, cycles):
    """A single diagnostic change to a stored value after a silent wait."""
    if b not in (0, 1) or cycles < 0:
        raise ValueError("expected one bit and a nonnegative number of cycles")
    when = 17 * cycles
    wire = site + when
    first, _ = hits(site, 1, 25, b * 0x540, when + deadline(wire), (when, wire))
    return first


def alignments(site, mask):
    """Replay all 442 possible placements on the field."""
    return [(p, k) for p, k in product(range(17), range(26))
            if hits(site, p, k, mask, deadline(site))[0] is None]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--site", type=int, default=53)
    parser.add_argument("--wait", type=int, default=10, help="silent cycles before the edit")
    parser.add_argument("--placements", action="store_true")
    args = parser.parse_args()
    if args.site < 53 or args.wait < 0:
        parser.error("use a site of at least 53 and a nonnegative wait")
    for a, b in product(range(2), repeat=2):
        print("ordinary", gate(args.site, a, b))
        print("sum edit", gate(args.site, a, b, alter_sum=True))
    for b in range(2):
        print("delayed edit", args.wait, "cycles, stored", b, "first",
              after_wait(args.site, b, args.wait))
    if args.placements:
        for mask in (1, 5):
            print("no hit through", deadline(args.site), "for mask", mask,
                  alignments(args.site, mask))


if __name__ == "__main__":
    main()
