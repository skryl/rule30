"""Shared 16-way receiver for the unguarded Apex launch."""

from functools import cache

from research.tag_relay.sixteen_return.tag_relay_sixteen_message import advance

from research.hidden_tile.holly_receiver.hidden_tile_holly_receiver import step, stock
from research.tag_relay_apex.overview.tag_relay_apex_lane import DELAY

WIDTH = 1661
TICKS = 1360
FACE = int(
    "69bac41c0638a2050cada1335ebdedab078625d716d53ae10d5a6f97a2576a59d3db19d8b9c7"
    "a56c4dbf85bc6f5e9db84bc6843315abc19db56e794a4ad3a2e793a0f5309ed075bf42dd161a"
    "9457d84091620afa9b0b88192e558ca68162983054717dc42617ecd8d8ad368303a3feb70cee"
    "4b46de43e16f5d577956ad6e38922ecdff4215e67332d6c4e4e94b5f3c36a9c9d79cf6d908ea"
    "566fc59bdaaa0c48c34465a9d468e3529f20a147f00368d0996fd748559ec2eb8b6eb33f3c16"
    "e84ba4a29355eefa1b7ad8bbb449cc80720",
    16,
)
MESSAGES = (
    16008408160, 96062050871, 97698805507, 119202814176,
    206905737662, 108713688955, 106371359806, 246228461040,
    7701531843, 73249958115, 268378935640, 212059573710,
    115210604659, 110310769823, 216011857432, 248656347136,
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
