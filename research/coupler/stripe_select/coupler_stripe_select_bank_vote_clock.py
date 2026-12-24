"""Read the 38-cell start pattern on every tick of the returning two-output gate."""

from argparse import ArgumentParser
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank_vote import PERIOD, seed, word
from research.general.orbits.orbits import sample


CLASS = 0x95959a59000000000000000000000000a656a66500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000f00f00000000a060606000000000909005090ff0000000000000
TAILS = 0xDE0D3D3, 0xDE2D3D3


def marked(bits):
    value = int(bits[::-1], 2)
    tail = value >> 10
    return tail == TAILS[1] or (tail == TAILS[0] and CLASS >> (value % 1024) & 1 == 1)


def replay(p, q, r, cycles=4, backend="auto"):
    if cycles <= 0:
        raise ValueError("supply a positive cycle count")
    windows = [(t, t-6, 38) for t in range(cycles*PERIOD+1)]
    engine, frames = sample(seed(p, q, r), windows, backend)
    starts = tuple(t for t, bits in enumerate(frames) if marked(bits))
    expect = tuple(range(0, cycles*PERIOD+1, PERIOD))
    if starts != expect:
        raise AssertionError((p, q, r, starts))
    for s, t in zip(starts, starts[1:]):
        before, after = frames[s+15], frames[t]
        if before[7:10:2] != after[7:10:2]:
            raise AssertionError(("reused data", s, t))
    return engine, starts


def classes():
    """Reconstruct the small certificate by direct moving-frame iteration."""
    sets = [set(), set()]
    for p, q in product(range(2), repeat=2):
        start = x = word(p, q, 0) << 6
        parity = 0
        while x % 1024 not in sets[parity]:
            sets[parity].add(x % 1024)
            for _ in range(1024):
                x ^= (x >> 1) | (x >> 2)
            if x >> 10 != TAILS[0]:
                raise AssertionError("missing slow return")
            parity ^= 1
        if x != start or parity:
            raise AssertionError("unexpected cycle")
    a, b = sets
    if a & b or sum(1 << k for k in a) != CLASS:
        raise AssertionError("bad class certificate")
    return len(a), len(b)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--cycles", default=4, type=int)
    args = parser.parse_args()
    print("class sizes", *classes())
    for pins in product(range(2), repeat=3):
        engine, starts = replay(*pins, args.cycles, args.backend)
        print(engine, pins, *starts)


if __name__ == "__main__":
    main()
