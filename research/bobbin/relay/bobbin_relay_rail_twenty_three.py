"""A 23-tick count toggles a bit inside 242 rays.

The optional quotient search uses packed 46-bit trit planes. Ordinary
Rule 30 samples use orbit_fast by default when available.
"""
from argparse import ArgumentParser
from collections import deque

from research.bobbin.relay.bobbin_relay_rail_fifteen import cross, masks
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

PULSE = "12120021212121212120222"
ROTATED = PULSE[17:] + PULSE[:17]
MARKER = "21212122220212122001220122212122001220"
HEAD = (0xACA1E9, 0x86015F)
PLATE = (
    0x2824C7B0392A0CDA7C25575E78B61DDD924A16428B7D12BCF51837CE93951,
    0x2AC246039F8BC2200233FB227280DE3858988E448758E83F49E1EF62C06D1,
)
WIDTH = 242


def _key(opened: int, hot: int, hidden: bool) -> int:
    """Identify the 46 simultaneous rotations of a pair of trit planes."""
    mask = (1 << 46) - 1
    runs = hot if hot not in (0, mask) else opened
    if runs in (0, mask):
        return ((opened << 46 | hot) << 1) | hidden
    # Try rotations ending on a longest run of ones. Rotating the
    # original state permutes the candidates, preserving their maximum.
    while runs & (runs-1):
        longer = runs & (runs << 1 | runs >> 45)
        if not longer:
            break
        runs = longer
    pair = 0
    while runs:
        offset = (runs & -runs).bit_length()
        a = (opened | opened << 46) >> offset & mask
        b = (hot | hot << 46) >> offset & mask
        pair = max(pair, a << 46 | b)
        runs &= runs-1
    return pair << 1 | hidden


def search() -> tuple[int, int]:
    """Find a shortest hidden cycle from this pulse to any of its rotations.

    Each ray chooses an initial bit. A 46-tick closed column requires
    even parity of the incoming nonzero trits. The two choices of bit
    exhaust its successors. The quotient identifies equivalent shifts
    of the whole vertical clock.
    """
    a, b = masks(PULSE*2)
    stop = _key(a, b, True)
    queue = deque([(a, b, False, 0, 0)])
    seen = {_key(a, b, False)}
    while queue:
        a, b, hidden, width, word = queue.popleft()
        for bit in (0, 1):
            c, d = cross(a, b, bit, 46)
            if c.bit_count() & 1:
                continue
            different = hidden or bool(((c ^ c >> 23) | (d ^ d >> 23)) & ((1 << 23)-1))
            key = _key(c, d, different)
            if key == stop:
                return width+1, word | bit << width
            if key not in seen:
                seen.add(key)
                queue.append((c, d, different, width+1, word | bit << width))
    raise ValueError("no return with an internal change")


def clock(word: int, trits: str) -> tuple[int, str]:
    """Ordinary forward ticks. Both input and output are chronological."""
    out = []
    for q in trits:
        pair = word >> (WIDTH-2)
        out.append(str(min(pair, 2)))
        word ^= word << 1 | word << 2 | ((1 << int(q))-1)
        word &= (1 << WIDTH)-1
    return word, "".join(out)


def layout(count: int, bit: int) -> Row:
    """Two demonstrated headers. All rays west of the strobe are blank."""
    if count not in (0, 1) or bit not in (0, 1):
        raise ValueError("expected count and plate bit in {0,1}")
    x = HEAD[count] | PLATE[bit] << 24 | 1 << 266
    return Row(f"{x:0267b}", -266)


def read(row: Row, ticks: int, *, backend="auto"):
    """Read both plate outputs at each epoch in a single forward run."""
    if ticks < 1:
        raise ValueError("expected one or more sample pairs")
    samples = []
    for j in range(ticks):
        t = 23*j + 195
        for dt, ray in ((0, 265), (1, 265), (1, 266), (2, 266)):
            samples.append((t+dt, t+dt-ray, 1))
    engine, values = sample(row, samples, backend)
    return engine, ["".join(values[i:i+4]) for i in range(0, len(values), 4)]


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--search", action="store_true", help="run the packed pulse search")
    args = p.parse_args()
    if args.search:
        width, w = search()
        print(f"{width} rays, {w:#x}")
    for k in (0, 1):
        for b in (0, 1):
            engine, words = read(layout(k, b), k+1)
            print(f"count {k}, initial bit {b}, port+strobe {' '.join(words)}, {engine}")


if __name__ == "__main__":
    main()
