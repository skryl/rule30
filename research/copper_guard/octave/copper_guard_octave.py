"""Replay a one-column 00 detector on the Quick clock and a remote gate."""

from functools import lru_cache

from research.general.orbits.orbits import first, rewind, sample
from research.quick.jump.quick_jump import PATCH, PERIOD, Q7, column
from research.general.rule30.rule30 import Row

WEST = "".join(map(str, PERIOD))
BRIDGE = ("1010101110", "1110111110")


def cap(phase, right):
    """The unedited Quick clock up to and including site zero."""
    def read(i):
        return str((column(i) >> (phase % 8)) & 1)
    left = "".join(read(i) for i in range(8, 15))
    return Row("".join(read(i) for i in range(7, -1, -1)) + right, -7, left, "0")


def timed(row, phase, backend="auto"):
    """Two local samples predict the whole verdict under a Quick cap."""
    t = 7 - phase % 8
    _, (r,) = sample(row, [(t, 1, 7)], backend)
    if r[0] == "1":
        return t + 1
    if r[1:4] == "001" and not (r[4] == "1" and "1" in r[5:]):
        return t + 9
    return None


@lru_cache(maxsize=8)
def rail(n, polarity, backend):
    commands = "1111110" * (606 + 10*n) + BRIDGE[polarity]
    return rewind(commands, WEST, 31 * (len(commands) // 2), backend)


def initial(n, g, a, b, suffix="", backend="auto"):
    """Common periodic tails. Bits are ordered from the west to the east."""
    if n < 0 or g not in range(16) or a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected nonnegative block, four-bit gate and two bits")
    f = min(g, 15-g)
    polarity = (15-f if f < 6 else f) == g
    left = rail(n, polarity, backend)
    d = 4242 + 70*n
    east = [str((Q7 >> (i % 15)) & 1) for i in range(1, d+26)]
    mask = PATCH[f] ^ (a << 19) ^ (b << 21)
    for j in range(23):
        if mask >> j & 1:
            k = 915 + 15*n + j - 1
            east[k] = str(1 - int(east[k]))
    return Row(left + "".join(east) + suffix + "1", 1-len(left), WEST, "0")


def replay(row, n, passes=3, *, edit=False, backend="auto"):
    """Return the literal pre-edit carrier, first 00 and later NAND inputs.

    The optional change at site six is a causal diagnostic only.
    """
    d = 4242 + 70*n
    flip = (d, 6) if edit else None
    end = d + 20 + 10*passes
    engine, hit = first(row, "00", end, backend, vertical=True, flip=flip)
    windows = [(d, 6, 1)]
    if hit is None:
        for k in range(passes):
            t = d + 20 + 10*k
            windows.extend([(t+1, 3, 2), (t+7, 2, 1), (t+8, 1, 2)])
    _, readings = sample(row, windows, backend, flip=flip)
    gates = []
    for u, v, w in zip(readings[1::3], readings[2::3], readings[3::3]):
        y = int(u != "11")
        if (v, w) != (str(y), str(1-y)+str(y)):
            raise AssertionError(("NAND", u, v, w))
        gates.append(u)
    return engine, int(readings[0]), hit, gates


if __name__ == "__main__":
    for gate in range(16):
        for i in range(4):
            x = initial(0, gate, i & 1, i >> 1, "111000")
            for toggle in (False, True):
                used, pulse, time, later = replay(x, 0, 5, edit=toggle)
                expected = ((gate >> i) & 1) ^ toggle
                if time != (4252 if expected else None):
                    raise AssertionError((gate, i, toggle, pulse, time))
    print(f"{used}: 64 autonomous runs and 64 site-six diagnostics, five later NANDs per silent run")
