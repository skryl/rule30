"""Shared 16-way receiver for the eastbound Holly Four launch."""

from functools import cache

from research.hidden_tile.holly_receiver.hidden_tile_holly_receiver import step, stock
from research.tag_relay.sixteen.tag_relay_sixteen import DELAY

WIDTH = 1241
TICKS = 985
FACE = int(
    "55961baece66139eb5b4f171e2ba3aff7a4a92c320d8ef91b5134bc160983816c11d2612cd20"
    "f60270aad2e7a112aaa48da646158a6a502828256a1934aa1074394364e3af829a775f33929b"
    "4833db9306c7f7695584862246f42b78c01c9ac8a46e8f81abcf261adbd00573673d765cefeb"
    "0b03329e9570564597d383bfa4a0e09bb8c0f013e0d5f8f298b13554ad018af4118ab289b733"
    "5be71b",
    16,
)
MESSAGES = (
    243220050071, 55180666817, 4921126346, 67868907178,
    209077968610, 176318404415, 161770844285, 34884646189,
    125500044854, 12141603318, 269787698073, 205656161758,
    248751026009, 166510279862, 230927481367, 62111411215,
)


@cache
def advance(mask, last):
    """The six-bit version of the five-bit Holly Nine edge calculation."""
    possible = {step(last + 4*v) & 63 for v in range(64) if mask >> v & 1}
    varying = 64
    head = next(iter(possible))
    for v in possible:
        varying |= head ^ v
    keep = (varying & -varying).bit_length()-1
    suffix = {(v >> keep) + (u << (6-keep)) for v in possible for u in range(1 << keep)}
    return keep, sum(1 << v for v in suffix)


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
