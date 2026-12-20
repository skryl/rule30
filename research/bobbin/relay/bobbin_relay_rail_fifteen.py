"""Replay the 15-trit counter by parallel XOR across inverse-scan depths.

The horizontal sweep visits the initial ray bits once, in increasing order.
Each bigint holds one bit per inverse scan. Lean relates this computation
to exact forward dates. This replay skips the exponential tick intervals.
"""

import argparse
from dataclasses import dataclass

PULSE = "212020212121210"
MARKER = "02122"
RECORDS = (
    0x3BF8586BB426A65133E501EBA9BC1854971A81BFA633BF1FEB87CBDDBEE,
    0x3BF8586BB426BFA5961901EB6CF24D845C7FCA769601DE27ABB3CBDDBEE,
)
WIDTH = 237


def masks(trits: str) -> tuple[int, int]:
    """Return the open and hot planes, lowest depth in the low bit."""
    return tuple(int("".join(str(int(c >= s)) for c in trits[::-1]), 2)
                 for s in "12")


def cross(opened: int, hot: int, bit: int, depth: int) -> tuple[int, int]:
    """Solve y[i] XOR y[i-1] = opened[i], given y[-1] = bit."""
    mask = (1 << depth) - 1
    y = opened ^ bit
    d = 1
    while d < depth:
        y ^= y << d
        d <<= 1
    y &= mask
    return hot | y, y


def iterate(planes, word: int, width: int, depth: int):
    for i in range(width):
        planes = cross(*planes, (word >> i) & 1, depth)
        yield planes


def image(code: str) -> int:
    """Encode the initial prefix. No counts or execution history are loaded."""
    if len(code) % 2 or set(code) - set("01"):
        raise ValueError("expected complete pairs of bits")
    return 7 | sum(RECORDS[int(b)] << (5 + WIDTH*i) for i, b in enumerate(code))


@dataclass(frozen=True)
class Contact:
    step: int
    count: int
    high: int
    bits: str

    @property
    def tick(self) -> int:
        return (1 << (479 + 474*self.step)) - (45*self.step + 1)


def decode(planes, reference, j: int) -> int:
    """Locate the first departure from a repeated pulse in the actual trace."""
    u, v = (p >> (45*j) for p in planes)
    diff = (u ^ reference[0]) | (v ^ reference[1])
    if not diff:
        raise ValueError("missing end marker")
    offset = (diff & -diff).bit_length() - 1
    if offset % 15 or ((u >> offset) & 31, (v >> offset) & 31) != masks(MARKER):
        raise ValueError(f"bad marker at order {j}")
    return offset // 15


def contacts(code: str) -> list[Contact]:
    """Include one final observation of the unmodified HOLD extension."""
    raw = image(code + "01")
    orders = len(code) // 2
    depth = 60*orders + 5
    ref = masks(PULSE*(orders + 1))
    planes = (0, 0)
    for planes in iterate(planes, raw, 5, depth):
        pass
    history = []
    for j in range(orders + 1):
        # Read the counter before touching this pair. The horizon contributes
        # a single HOLD to display the final state at the same three rays.
        count = decode(planes, ref, j)
        high = (planes[1] >> (45*j)) & 1
        pins = ""
        for slot in (2*j, 2*j+1):
            word = (raw >> (5 + WIDTH*slot)) & ((1 << WIDTH) - 1)
            for i, planes in enumerate(iterate(planes, word, WIDTH, depth)):
                if i == 30:
                    pins += str((planes[1] >> (45*j)) & 1)
        if pins == "00" and not high:
            raise ValueError(f"decrement at zero at order {j}")
        history.append(Contact(j, count, high, pins))
    return history


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pairs", nargs="*", default=["11", "11", "01", "00", "10", "00"])
    args = parser.parse_args()
    print("step  count  nonzero  pair  time")
    for c in contacts("".join(args.pairs)):
        print(f"{c.step:4}  {c.count:5}  {c.high:7}  {c.bits:4}  "
              f"2^{479+474*c.step} - {45*c.step+1}")


if __name__ == "__main__":
    main()
