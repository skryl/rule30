"""Independent mask replay for the synchronous three-bit Rule 30 lookup."""

from argparse import ArgumentParser
from functools import cache

from research import REPO_ROOT
from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair import field
from research.general.grid_revisit.grid_revisit_visit import Q
from research.general.grid_revisit.grid_revisit_visit_quad_meet import FENCE


WIDTH = 794
TICKS = 580
PREFIX = "10011100100011111000110111"


@cache
def _codes():
    """Use the exact choices verified by Lean."""
    text = (REPO_ROOT / "Rule30/BobbinLogicTailBoundaryPulseTableCodes.lean").read_text()
    raw = text.split("def choices : List Nat := [", 1)[1].split("]", 1)[0]
    codes = tuple(int(v, 16) for v in raw.split(","))
    if len(codes) != 256 or any(v.bit_count() != 10 or v >= 2**20 for v in codes):
        raise ValueError("invalid lookup table certificate")
    return codes


def load(f):
    """Return 794 raw cells, increasing ray order, independent of the address."""
    if not isinstance(f, int):
        values = tuple(f)
        if len(values) != 8 or any(v not in (0, 1) for v in values):
            raise ValueError("expected eight booleans in address order")
        f = sum(int(v) << j for j, v in enumerate(values))
    if f not in range(256):
        raise ValueError("expected an eight-bit mask")
    return field(PREFIX+f"{_codes()[f]:020b}"[::-1])


def wide(word):
    """Expand one certificate from tail_lookup 16 --dump, in increasing ray order."""
    if word not in range(1 << 26) or word.bit_count() != 13:
        raise ValueError("expected a balanced 26-bit choice word")
    prefix = f"{0x1a7f87ffe0fbcfdfefe7e67:089b}"[::-1]
    return field(prefix+f"{word:026b}"[::-1])


def evidence(data, arrival, ticks):
    """One and zero masks. Every unspecified later input cell is left open."""
    width = len(data)
    if not width or set(data)-{"0", "1"} or set(arrival)-{"0", "1", "2"} or ticks < 0:
        raise ValueError("invalid strip, input history or sample time")
    limit = (1 << width)-1
    ones = int(data[::-1], 2)
    for q in arrival[:ticks]:
        east = (ones << 2) | int(q)
        ones = (ones ^ (east | (east >> 1))) & limit
    zeros = ones ^ limit
    for _ in range(len(arrival), ticks):
        high = (ones << 1) | (ones << 2)
        low = (zeros << 1) & (zeros << 2)
        ones, zeros = ((ones & low) | (zeros & high),
                       (zeros & low) | (ones & high))
    return ones, zeros


def read(data, i):
    """Only the arrival history carries the chosen address."""
    if len(data) == WIDTH and i in range(8):
        ticks = TICKS
    elif len(data) == 2084 and i in range(16):
        ticks = 1478
    else:
        raise ValueError("address does not fit the selected lookup field")
    ones, zeros = evidence(data, Q*i+FENCE, ticks)
    if (ones ^ zeros) >> (len(data)-1) != 1:
        raise ValueError("the later history could affect this sample")
    return ones >> (len(data)-1)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("mask", type=lambda s: int(s, 0), help="eight bits, address zero first")
    args = parser.parse_args()
    data = load(args.mask)
    print("field rays", len(data), "ticks", TICKS, "output ray offset", WIDTH-1)
    print("addresses 0 through 7", "".join(str(read(data, i)) for i in range(8)))


if __name__ == "__main__":
    main()
