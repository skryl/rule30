"""Two independent chances for the stationary report on one copy row."""
from argparse import ArgumentParser
from functools import lru_cache

from research.compass_bell_seven_sound.rivet_reprise import compass_bell_aperture_seven_sound_rivet_reprise as original
from research.compass_bell_seven_sound.rivet_pin.compass_bell_aperture_seven_sound_rivet_pin import Clock, WEST, fit, packed
from research.compass_bell_seven_sound.rivet_reprise.compass_bell_aperture_seven_sound_rivet_reprise import HEADS, T, WIDTH, walk
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import CLOCK, COLUMNS, PACKET, SAFE
from research.watch_head.sentry.watch_head_sentry import tick

TRAIL = (124, 102)
FLIPS = {
    "high": (), "low": (HEADS[0],), "early": (HEADS[1],),
    "miss": (TRAIL,), "later": (HEADS[2],), "both": (TRAIL, HEADS[2]),
}
CASES = {
    "high": (22, 150, PACKET), "low": (26, 239, 1116),
    "early": (23, 8, 92), "miss": (0, 3, PACKET),
    "later": (22, 150, PACKET), "both": (0, 5, 1116),
}


@lru_cache(maxsize=1)
def reference():
    """Change just one relay at tick 124, then invert to tick zero."""
    return fit(walk(original.reference(), 124) ^ 1 << 2177, 2226, 0, 124)


def strip(mode, upto=916):
    """Exact upper half-row. Its origin shifts right by one per tick."""
    if mode not in FLIPS or upto < 0:
        raise ValueError("invalid history or tick")
    z = reference()
    last = 0
    for t, dx in FLIPS[mode]:
        if t > upto:
            break
        z = walk(z, t-last) ^ 1 << (WIDTH+dx-t)
        last = t
    return walk(z, upto-last)


def verify(mode):
    """Independent packet or lock check on the intact western field."""
    k, wait, expect = CASES[mode]
    width = 2132-41*k
    z = strip(mode)
    if any((z >> i & 1) != (COLUMNS[(2131-i) % 533] >> 8 & 1)
           for i in range(width)):
        raise AssertionError("broken field")
    z >>= width
    for t in range(wait):
        c = CLOCK >> ((8+k+t) % 13) & 1
        if not c and z & 1:
            raise AssertionError("early 01")
        z = tick(z, c)
    phase = (8+k+wait) % 13
    if expect == PACKET:
        if phase != 11 or z & 65535 != PACKET:
            raise AssertionError("absent packet")
        return 916+wait+129*(981-k)+1
    if phase or z & 2047 != expect or expect not in SAFE:
        raise AssertionError("absent lock")
    return None


@lru_cache(maxsize=1)
def common():
    """Fit the entire common strip once, with no data argument."""
    width = 40*916
    v = int("".join(str(COLUMNS[i % 533] >> 8 & 1) for i in range(width)), 2)
    return fit(v, width, reference(), 916) | reference() << width


def board(bit=1, n=0):
    if bit not in (0, 1) or n < 0:
        raise ValueError("invalid bit or distance")
    z = common() ^ ((1-bit) << (40*916+WIDTH+20))
    return Row(f"{z:038866b}"[::-1], 534+533*n, WEST, "0")


def replay(mode, n=0, through=None):
    """Observe the fixed station every tick. Edits are separate diagnostics."""
    if through is None:
        through = 127560+1677*n
    if mode not in FLIPS or through < T:
        raise ValueError("include the second generated command")
    data = board(int(mode != "low"), n)
    lo = -11-through
    root = 39373+533*n
    flips = {} if mode == "low" else dict(FLIPS[mode])
    x = packed(data, lo, root+27+through-lo)
    samples = dict(HEADS+(TRAIL,))
    taps = []
    monitor = Clock()
    for t in range(through+1):
        if t in flips:
            x ^= 1 << (root+flips[t]-lo)
        if t in samples:
            taps.append(x >> (root+samples[t]-lo) & 1)
        monitor.step(t, x >> (-11-lo))
        x = (x << 1) ^ (x | x >> 1)
    return tuple(taps), monitor.result()


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--distance", type=int, default=0)
    parser.add_argument("--raw", choices=tuple(FLIPS)+("all",))
    args = parser.parse_args()
    for mode in FLIPS:
        if args.raw not in (None, mode, "all"):
            continue
        expected = verify(mode)
        if expected is not None:
            expected += 1677*args.distance
        print(mode, "first loss", expected)
        if args.raw:
            samples, clock = replay(mode, args.distance)
            print("at ticks 0, 98, 124, 882", samples, "first 0010", clock.horizontal)
            if clock.horizontal != expected:
                raise AssertionError("stationary observation")


if __name__ == "__main__":
    main()
