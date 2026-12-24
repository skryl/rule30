"""Three arbitrary consecutive words on a fixed sequence of distant pins.

The arithmetic check uses residues only. The native replay separately
measures much closer locations on a finite prefix of the all-zero input.
"""
from argparse import ArgumentParser
from itertools import product

from research.bobbin.relay.bobbin_relay_rail_twenty_three_reset import patch
from research.bobbin.relay.bobbin_relay_rail_twenty_three_watch import phases
from research.general.orbits.orbits import sample

CYCLE = "".join(str(w >> 4 & 1) for w in phases())


def target(t: int, triple: str) -> int:
    """Least nominal phase of the same parity showing these three values."""
    if len(triple) != 3 or set(triple) - {"0", "1"}:
        raise ValueError("expected three bits")
    return next(r for r in range(t % 2, 46, 2) if (CYCLE*2)[r:r+3] == triple)


def coefficients(t: int, first: str, second: str, third: str) -> list[int]:
    """Digits of a witness time. Each digit multiplies the previous return period."""
    if not 0 <= t < 7993:
        raise ValueError("expected a starting operation between 0 and 7992")
    result = []
    for bits in zip(first, second, third, strict=True):
        r = target(t, "".join(bits))
        step = (r - t) % 23
        result.append(step)
        t = (t+24*step) % 46
        if t != r:
            raise AssertionError("misaligned phase")
    return result


def compact(through=10000, backend="auto", *, stride=0):
    """Finite experiment on neighboring pins 3, 4, 5. The theorem uses wider gaps."""
    if through < 2 or stride < 0:
        raise ValueError("expected at least two ticks and nonnegative stride")
    requests = [(t+stride*i, t+stride*i-5-372*i, 1)
                for t in range(through+1) for i in (3, 4, 5)]
    requests.sort()
    engine, raw = sample(patch(0, ""), requests, backend)
    by_pos = dict(zip(requests, raw, strict=True))
    words = ["".join(by_pos[t+stride*i, t+stride*i-5-372*i, 1] for i in (3, 4, 5))
             for t in range(through+1)]
    seen = {}
    for t in range(through-1):
        seen.setdefault(tuple(words[t:t+3]), t)
    return engine, seen


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=10000)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for t in range(46):
        for bits in product("01", repeat=3):
            coefficients(t, *bits)
    print("All 46 starting phases and eight desired triples align.")
    for stride in (0, 230):
        engine, seen = compact(args.through, args.backend, stride=stride)
        print(f"{engine}, stride {stride}, {len(seen)}/512 triples, last new at {max(seen.values())}")


if __name__ == "__main__":
    main()
