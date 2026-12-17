"""Read five simultaneous cells on the 44-phase moving register."""

from research import REPO_ROOT
from functools import lru_cache
from pathlib import Path
from re import search

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_apex_clear.hidden_tile_holly_apex_clear import _certificate
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

KEY = 13837619
WEST, PERIOD = 928, 687
TAPS = (23, 25, 30, 33, 35)
ENCODE = (21, 30, 26, 20, 1, 23, 16, 19, 15, 38, 24, 37, 42, 14, 13, 2,
          3, 6, 5, 4, 22, 8, 10, 29, 11, 7, 18, 31, 12, 0, 32, 9)


@lru_cache(maxsize=1)
def states():
    """Use exactly the 44 input cylinders checked by the Lean proof."""
    lean = (REPO_ROOT/"Rule30"/"HiddenTileHollyFortyFourCode.lean").read_text()

    def field(name):
        return tuple(map(int, search(r"def "+name+r" [^\n]+ := \[([0-9, ]+)\]", lean)[1].split(",")))

    return tuple(zip(field("code"), field("width"), strict=True))


def live(i):
    current = evolve(states()[i][0], 3)
    return sum((current >> (j-3) & 1) << k for k, j in enumerate(TAPS))


def certificates():
    """Regenerate the exact outgoing six-bit suffix certificates."""
    pairs = tuple(evolve(KEY, k) & 3 for k in range(18))
    for i, (x, w) in enumerate(states()):
        z, n, c = _certificate((x << 24) | KEY, w+24, pairs)
        y, m = states()[(i+1) % 44]
        if n < m or z % (1 << m) != y:
            raise AssertionError(("capture", i, z, n))
        yield c


@lru_cache(maxsize=1)
def western_bits():
    """List the fixed western supply in order −1, −2, …"""
    mask = (1 << 36)-1
    near = (KEY | (states()[0][0] << 24)) & mask
    bits = list(word(KEY, 24)[::-1])
    while len(bits) < WEST+PERIOD+36:
        b = ((near >> 23) ^ evolve(near << 1, 18)) & 1
        bits.append(str(b))
        near = ((near << 1) | b) & mask
    if bits[WEST:WEST+36] != bits[WEST+PERIOD:]:
        raise AssertionError("period does not close")
    return "".join(bits)


def board(value, *, right="0"):
    if value not in range(32):
        raise ValueError("expected a five-bit word")
    bits = western_bits()
    i = ENCODE[value]
    return Row(bits[:WEST][::-1]+word(states()[i][0], 60), -WEST,
               left=bits[WEST:WEST+PERIOD], right=right)


def replay(value, laps=3, *, right="0", backend="auto"):
    if laps < 1:
        raise ValueError("choose a positive number of laps")
    row = board(value, right=right)
    want = []
    for step in range(44*laps+1):
        i = (ENCODE[value]+step) % 44
        x, w = states()[i]
        t, j = 18*step, -6*step
        want.append((t, j, word(x, w)))
        want.extend((t+3, j+offset, b) for offset, b in zip(TAPS, word(live(i), 5), strict=True))
        if not step % 44 and live(i) != value:
            raise AssertionError(("word", value, step, live(i)))
    engine, got = sample(row, [(t, j, len(bits)) for t, j, bits in want], backend)
    for (t, j, bits), seen in zip(want, got, strict=True):
        if seen != bits:
            raise AssertionError((value, t, j, bits, seen))
    return engine, got[-5:]


if __name__ == "__main__":
    for v in range(32):
        name, bits = replay(v, laps=8)
        print(name, v, "".join(bits))
