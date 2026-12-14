"""Reference trajectory for the adjustable Rule 30 NAND link."""
from itertools import product
from random import Random

SPACER = 0x5a6a594a7e8e5286a38da1b59373ad78dcf15e2a1c423197109ea5d5e7bdc169ef65
BASE = 0x2a90a86d78a97108c61c578a87109ef655a7bdc169ef65
MASK_Y = 0x7216a4beeffe949a80000000000000000000000000


def encode(x, y, c, n):
    """Increasing site order as a tuple. Site zero starts the receiver."""
    if any(i not in (0, 1) for i in (x, y, c)) or n < 0:
        raise ValueError("expected three bits and a nonnegative spacer count")
    receiver = 11573 ^ (c << 3)
    sender = BASE ^ (x << 136) ^ (MASK_Y if y else 0)

    def bits(value, length):
        return tuple((value >> j) & 1 for j in range(length))

    return bits(receiver, 15) + bits(SPACER, 272) * n + bits(sender, 182)


def replay(x, y, c, n, random_seed=None):
    data = encode(x, y, c, n)
    # The leftmost observed frame coordinate starts at zero.
    # Right extras can be arbitrary. Cover each queried light cone.
    ticks = 150 + 221*n
    extras = 2*ticks + 1
    row = sum(bit << j for j, bit in enumerate(data))
    if random_seed is not None:
        row |= Random(random_seed).getrandbits(extras) << len(data)
    z = 1 - (x & y)
    readings = []
    for t in range(1, ticks+1):
        # Rule 30 in the frame translated one cell right at each tick.
        row ^= (row >> 1) | (row >> 2)
        if t >= 136 and (t - 136) % 221 == 0:
            k = (t - 136) // 221
            offset = 15 + 272*(n-k)
            found = (row >> offset) & 7
            assert found == 4 + z
            assert (row & 32767) == 11573 ^ (c << 3)
            readings.append((t, offset+t, found & 1))
    assert row & 1 == 1 - (z & c)
    return readings, (ticks, ticks, row & 1)


if __name__ == "__main__":
    for a, b, c in product(range(2), repeat=3):
        for n in (0, 1, 2, 3, 4, 10, 23):
            for tail in (None, 5, 2963):
                replay(a, b, c, n, tail)
    print("Verified 168 trajectories")
    print(replay(1, 0, 1, 5))
