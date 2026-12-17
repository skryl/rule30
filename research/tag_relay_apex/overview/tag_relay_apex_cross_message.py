"""Shared 16-way receiver for the unguarded Apex launch."""

from functools import cache

from research.tag_relay.sixteen_return.tag_relay_sixteen_message import advance

from research.hidden_tile.holly_receiver.hidden_tile_holly_receiver import step, stock
from research.tag_relay_apex.overview.tag_relay_apex_lane import DELAY

WIDTH = 1518
TICKS = 1249
FACE = int(
    "d37588380c71440a195b4266bd7bdb560f0c4bae2daa75c21aa9220a686f8afa961feb4a4eab"
    "470479853fcbc89e49b1cfeba543407d38f36f6864add27c4f785322a9044466344a75ee0943"
    "760e766909784b29e2bace1275663821dafdc2180080632c978ff0b9ee9e066e732e8cf0d031"
    "004a36e830ac4a6500050ba75146f78598ec7f149dfe7883a2d4826c362824f462ef1b324875"
    "d3a2aedca902eb1af7b4618f7cc3166935face709296f2d4bade6f9e9b92d8f3245afb9fd76",
    16,
)
MESSAGES = (
    60116571170, 51788899810, 19774627575, 226854287983,
    214273520689, 132542120855, 271970748551, 267375569389,
    1764956313, 129809980077, 29010793950, 44102967554,
    128934352383, 181910222759, 7712314398, 56936502114,
)


def inspect(delay):
    """Compute the low-pair clock, certified width, message and Lean route."""
    wait = 9*delay
    z = FACE | (stock(93, 2*wait) << WIDTH)
    pairs = []
    for _ in range(wait):
        pairs.append(z & 3)
        z = step(z)
    contact = stock(93+11*wait, 2*delay+2) ^ (1 << (2*delay))
    z = (z % (1 << WIDTH)) | (contact << WIDTH)
    width, mask, route = WIDTH+2*delay+2, (1 << 64)-1, 0
    for t in range(wait, TICKS):
        if width < 2:
            raise AssertionError(("lost edge", delay, t, width))
        pairs.append(z & 3)
        keep, mask = advance(mask, (z >> (width-2)) & 3)
        route |= (keep + 8*mask) << (67*(t-wait))
        width += keep-2
        z = step(z)
    return tuple(pairs), width, z % (1 << 38), route


@cache
def clock():
    return inspect(0)[0]


if __name__ == "__main__":
    print("phase  delay  width  message")
    for i, delay in enumerate(DELAY):
        pairs, n, value, _ = inspect(delay)
        if pairs != clock() or n < 38 or value != MESSAGES[i]:
            raise AssertionError(i)
        print(f"{i:5}  {delay:5}  {n:5}  {value:11}")
