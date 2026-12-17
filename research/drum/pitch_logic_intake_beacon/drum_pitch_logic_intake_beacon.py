"""Watch a fixed spatial word at one stationary receiver on every tick."""

from argparse import ArgumentParser
from functools import lru_cache

from research.drum.pitch_logic.drum_pitch_logic import ENTRY, commands, tables
from research.drum.pitch_logic_intake.drum_pitch_logic_intake import STOCK
from research.drum.pitch_logic_intake_ternary.drum_pitch_logic_intake_ternary import ENDINGS, MUX, START, WIDTH, _west, compile_gate
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row, binary

CARRIER = tables()[0][11]
LAUNCH = 17472
BLOCKS = 449


def site(k):
    if not isinstance(k, int) or k < 0:
        raise ValueError("expected a nonnegative receiver index")
    return -8071-36*k


def tick(k):
    return LAUNCH+78*k


@lru_cache(maxsize=8)
def pattern(n=BLOCKS, backend="auto"):
    """One word, independent of the gate, assignment and receiver distance."""
    if not isinstance(n, int) or n < 1:
        raise ValueError("expected at least one carrier block")
    return _west(CARRIER*n, backend) + f"{ENTRY[3]:020b}"[::-1][:19]


def install(table, u, k, backend="auto", right="0"):
    """Take exactly enough western stock to cover the observation cone."""
    site(k)
    if not isinstance(u, int) or u not in range(8):
        raise ValueError("expected three input bits")
    i, update = compile_gate(table, (3, 1))
    seq = START + ENDINGS[i] + commands(2, update) + CARRIER*(BLOCKS+2*k)
    west = _west(seq, backend)
    a, c, d = u >> 2, (u >> 1) & 1, u & 1
    packet = STOCK ^ (a << 22) ^ (c << 61) ^ ((1-d) << 99)
    return Row(west + f"{packet:0{WIDTH}b}"[::-1], -7-len(west), "0", right)


def first(row, word, left, through, *, start=0, write=None):
    """Return (first tick, adjacent bit), or None. Compare every bit every tick.

    Optional write=(site, bit) changes the row just before the first
    comparison at start. All evolution before that tick is ordinary.
    """
    if not binary(word) or not 0 <= start <= through:
        raise ValueError("expected a nonempty word and 0 <= start <= through")
    if write is not None and write[1] not in (0, 1):
        raise ValueError("expected a one-bit replacement")
    lo = left-through
    width = len(word)
    x = int(cone(row, lo, left+width+1+through)[::-1], 2)
    mask, target = (1 << width)-1, int(word[::-1], 2)
    for t in range(through+1):
        # Low bit represents position lo+t after t Rule 30 updates.
        if t >= start:
            if t == start and write is not None:
                j, bit = write
                i = j-lo-t
                if 0 <= i < width+1+2*(through-t):
                    x = (x & ~(1 << i)) | (bit << i)
            region = x >> (through-t)
            if (region & mask) == target:
                return t, (region >> width) & 1
        x ^= (x >> 1) | (x >> 2)
    return None


def replay(table, u, k=0, backend="auto", right="0", *, write=None):
    """Run the ordinary first-hit test, or replace one earlier payload.

    A diagnostic write=(j, bit) uses the short word and watches
    from the instant of substitution. It does not alter any header bit.
    """
    row = install(table, u, k, backend, right)
    expected = (table >> u) & 1
    n, start, replacement = BLOCKS, 0, None
    if write is not None:
        j, bit = write
        if not isinstance(j, int) or not 0 <= j <= k or bit not in (0, 1):
            raise ValueError("expected an earlier or equal receiver index and a bit")
        n, start, replacement = 1, tick(j), (site(j)+19, bit)
        expected = bit
    word = pattern(n, backend)
    left = site(k)-57*n
    got = first(row, word, left, tick(k), start=start, write=replacement)
    if got != (tick(k), expected):
        raise AssertionError(("first report", table, u, k, got, expected))
    return got


def crosscheck(table, u, k=0, backend="auto", right="0"):
    """Independent raw windows. A short subword filters possible matches."""
    row = install(table, u, k, backend, right)
    word = pattern(BLOCKS, backend)
    left = site(k)-57*BLOCKS
    _, pieces = sample(row, [(t, left, 32) for t in range(tick(k)+1)], backend)
    possible = [t for t, s in enumerate(pieces) if s == word[:32]]
    if not possible:
        raise AssertionError("no candidate for the complete header")
    name, regions = sample(row, [(t, left, len(word)+1) for t in possible], backend)
    got = next(((t, int(s[-1])) for t, s in zip(possible, regions) if s[:-1] == word), None)
    if got != (tick(k), (table >> u) & 1):
        raise AssertionError(("sampled first report", table, u, k, got))
    return name, got


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=lambda s: int(s, 0), default=MUX)
    parser.add_argument("--station", type=int, default=0)
    parser.add_argument("--write", nargs=2, type=int, metavar=("STATION", "BIT"))
    parser.add_argument("--all", action="store_true", help="all 256 three-input truth tables")
    parser.add_argument("--backend", default="auto", choices=("auto", "scalar", "avx2", "avx512", "python"))
    args = parser.parse_args()
    k = args.station
    for table in range(256) if args.all else (args.table,):
        results = [replay(table, u, k, args.backend, write=args.write) for u in range(8)]
        print(f"{table:#04x} first tick {results[0][0]} site {site(k)+19} answers",
              "".join(str(b) for _, b in results), flush=True)
