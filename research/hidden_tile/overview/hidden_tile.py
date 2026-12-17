"""A launch cell and a hidden tile drive a one-shot seven-site Rule 30 alarm."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

TILES = (0x1CA53F4, 0x2CA53F4)
WORDS = tuple(f"{x:026b}"[::-1] for x in TILES)
MARKER = "1111111"


def _phase(tile, t):
    """Idle right-moving phase. Used only to prepare the initial patch."""
    x = TILES[tile]
    for _ in range(t % 17):
        y = x | ((x & 3) << 26)
        x = (y ^ ((y >> 1) | (y >> 2))) % (1 << 26)
    return x


def _reverse_byte(pair, byte):
    """Invert eight consecutive rays from right to left at installation."""
    first, second = pair & 1, pair >> 1
    result = 0
    for k in range(8):
        first, second = ((byte >> k) & 1) ^ (first | second), first
        result |= first << k
    return result, first + 2 * second


_BACK = tuple(tuple(_reverse_byte(pair, c) for c in range(256)) for pair in range(4))


@lru_cache(maxsize=4)
def calibration(triples):
    """Common lower word. No launch or label bit enters its construction."""
    if not isinstance(triples, int) or triples < 1:
        raise ValueError("a positive number of carrier triples is required")
    ticks = 68 * triples + 32
    width = 3 * ticks + 8
    # Bits are packed outwards from ray -ticks-1. The contact puts ones
    # on sites -1 through -7 and leaves a fixed alternating stripe beyond.
    cells = bytearray([0x7F] + [0x55] * ((width - 1) // 8))
    clock = [_phase(0, t) >> 24 for t in range(17)]
    for t in reversed(range(ticks)):
        pair = clock[t % 17]
        for j, byte in enumerate(cells):
            cells[j], pair = _BACK[pair][byte]
    return "".join(f"{byte:08b}" for byte in reversed(cells))[-width:]


def install(triples, launch, label):
    """Finite seed between the same period-two and period-26 tails."""
    if launch not in (0, 1) or label not in (0, 1):
        raise ValueError("launch and label must be bits")
    lower = calibration(triples)
    ticks = 68 * triples + 32
    data = lower + WORDS[0][-2:] + WORDS[label] + WORDS[0] * (3 * triples)
    data += WORDS[0][:11] + str(int(launch)) + WORDS[0][12:]
    return Row(data, -4 * ticks - 8, "10", WORDS[0])


@dataclass(frozen=True)
class Result:
    launch: int
    label: int
    stored: str
    contact: str
    hits: tuple[int, ...]


def replay(triples, extra=68, backend="auto", *, scalar=False):
    """Check each detector tick and the hidden tile at first arrival."""
    if extra < 0:
        raise ValueError("extra ticks must be nonnegative")
    results = []
    crossing = 68 * triples
    ticks = crossing + 32
    horizon = ticks + extra
    for launch in (0, 1):
        for label in (0, 1):
            row = install(triples, launch, label)
            windows = [(t, -6, 7) for t in range(horizon + 1)]
            # At this tick the two lowest rays of the moving tile
            # are at sites -30 and -29, independently of the distance.
            windows.insert(crossing, (crossing, -30, 26))
            name, data = sample(row, windows, backend)
            stored = data.pop(crossing)
            hits = tuple(t for t, word in enumerate(data) if word == MARKER)
            result = Result(launch, label, stored, data[ticks], hits)
            expected = Result(launch, label, WORDS[label], "111111" + str(launch & label),
                              (ticks,) if launch and label else ())
            if result != expected:
                raise AssertionError((result, expected))
            if scalar:
                for t, bits in enumerate(row.cone(-30, 0, horizon)):
                    word = "".join(map(str, bits))
                    if word[-7:] != data[t] or (t == crossing and word[:26] != stored):
                        raise AssertionError(("independent cone mismatch", triples, launch, label, t))
            results.append(result)
    return name, results


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--triples", type=int, default=3)
    parser.add_argument("--extra", type=int, default=68)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--scalar", action="store_true", help="also replay unpacked light cones")
    args = parser.parse_args()
    backend, results = replay(args.triples, args.extra, args.backend, scalar=args.scalar)
    print(backend, "through", 68 * args.triples + 32 + args.extra)
    for result in results:
        print(result)
