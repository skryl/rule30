"""Single marked Rule 30 tile driving the Penta mirror.

The clock-free gate inspects a 27-cell window in an unmodified Rule 30
orbit. Data lines in this version are still shift registers.
"""
from argparse import ArgumentParser

from research.general.orbits.orbits import cone
from research.penta.mirror.penta_mirror import P, Hit
from research.general.rule30.rule30 import Row

TILES = 0x1CA53F4, 0x2CA53F4
MASK = (1 << 27) - 1
TAGS = frozenset([
    17427037, 20396759, 29631257, 35346743, 37280283, 39673467,
    47680975, 51998985, 68591350, 86534712, 93628392, 94807444,
    97457634, 98738628, 108780566, 116807078, 132703528,
])


def seed(enabled=True):
    tile = format(TILES[0], "026b")
    return Row(format(TILES[enabled], "026b")[::-1], 1, tile, tile[::-1])


def orbit(p):
    for _ in range(17):
        yield p
        z = p | ((p & 3) << 26)
        p = (z ^ ((z >> 1) | (z >> 2))) & ((1 << 26) - 1)


PHASES = tuple(tuple(orbit(p)) for p in TILES)


def sensor(y, t, enabled=True):
    """Exact 27-site window via the two 17-phase tile tables."""
    q, r = divmod(y - t - 1, 26)
    a = PHASES[enabled and q == 0][t % 17]
    b = PHASES[enabled and q == -1][t % 17]
    return ((a | (b << 26)) >> r) & MASK


def raw_words(row, y, end):
    """Every window at fixed y by direct evolution on the light cone."""
    z = int(cone(row, y-end, y+27+end)[::-1], 2)
    for t in range(end+1):
        yield (z >> (end-t)) & MASK
        z ^= (z >> 1) | (z >> 2)


def place(D, N, k):
    return (P*D*(N+k) - (P*k+8+k % 2)) // 2


def base(D, N, i):
    """First marker cell installed in auxiliary site i."""
    if i == 0:
        return 0
    first = place(D, N, 0)
    if i < first:
        return i+8
    k = 2*((i-first) // (P*(D-1)))
    if i >= place(D, N, k+1):
        k += 1
    r = i-place(D, N, k)
    extra = min(2*r+24, P+1-2*(k % 2)) if r else 0
    return i + P*k + 8 + k % 2 + extra


def replay(D, N, bits, enabled=True):
    """Read every lit gate up to the last requested return on a small line."""
    if D < 2 or D % 2 or N < 1 or not bits or set(bits) - {"0", "1"}:
        raise ValueError("need even D >= 2, positive N and a nonempty bit string")

    def raw(t):
        k, phase = divmod(t, P)
        return int(bits[k]) ^ int(phase != 8) if 0 <= k < len(bits) else 1

    end = P*D*(N+len(bits)-1)
    hits = []
    k = 0
    while (i := place(D, N, k)) <= end:
        y = base(D, N, i)
        for t in range(end-i+1):
            if sensor(y, t, enabled) in TAGS:
                sent = t-i-k % 2
                hits.append(Hit(t, i, sent, raw(sent), t+i))
        k += 1
    return sorted(hits)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="10011")
    parser.add_argument("--off", action="store_true")
    parser.add_argument("--raw", action="store_true", help="evolve first marker panel directly")
    args = parser.parse_args()
    if args.raw:
        panel = base(2, 1, place(2, 1, 0))
        print("First panel", [(t, w) for t, w in
              enumerate(raw_words(seed(not args.off), panel, panel+20)) if w in TAGS])
    for hit in replay(2, 1, args.bits, not args.off):
        print(hit)
