"""Check the right-moving register by forward enumeration of boundary bits."""
import argparse
import random

COMMAND = 509
RESPONSE = (1, 85)


def matches(word, bit):
    return word % 8192 == 4521 if bit else word % 16 in (3, 5, 13)


def check(bit):
    mask = (1 << 17) - 1
    initial = {i for i in range(1 << 17) if matches(i, bit)}
    states = initial
    for tick in range(10):
        c = (COMMAND >> tick) & 1
        r = (RESPONSE[bit] >> tick) & 1
        assert all(x & 1 == r for x in states)
        assert c or r == (RESPONSE[1-bit] >> tick) & 1
        # Rightmost input is a fresh free bit on every tick.
        states = {((x << 1 | c) ^ (x | x >> 1 | a << 16)) & mask
                  for x in states for a in (0, 1)}
    assert all(x & 1 and matches(x >> 1, bit) for x in states)
    return len(initial), len(states)


def clock():
    """Bits of the left background outward from site -1."""
    u, v = COMMAND, RESPONSE[0]
    seen = {}
    left = []
    while (u, v) not in seen:
        seen[u, v] = len(left)
        left.append(u & 1)
        w = (u >> 1) ^ (u | v)
        u, v = w ^ ((w & 1) << 9), u
    assert seen[u, v] == 1 and len(left) == 102
    return left[1:]


def trace(bit, cycles, rng):
    """Direct Rule 30 updates on the common causal cone, with random noise."""
    left = clock()
    offset = 10 * cycles + 2
    x = sum(left[i % 101] << (offset-1-i) for i in range(offset))
    x |= 1 << offset | (4521 + 4*(1-bit)) << (offset+1)
    x |= rng.getrandbits(offset + cycles) << (offset+14)
    for k in range(cycles+1):
        j = offset + k
        assert matches(x >> (j+1), bit)
        for t in range(10 if k < cycles else 3):
            assert x >> j & 1 == COMMAND >> t & 1
            assert x >> (j+1) & 1 == RESPONSE[bit] >> t & 1
            if t == 2:
                assert x >> (j+1) & 1 == bit
            x = x << 1 ^ (x | x >> 1)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cycles", type=int, default=100)
    parser.add_argument("--seed", type=int, default=7)
    args = parser.parse_args()
    if args.cycles < 0:
        parser.error("cycles must be nonnegative")
    rng = random.Random(args.seed)
    print("left period", "".join(map(str, clock())))
    for value in (0, 1):
        print("bit", value, "initial and final prefix counts", check(value))
        trace(value, args.cycles, rng)
        print("last sample at site", args.cycles+1, "tick", 10*args.cycles+2)
