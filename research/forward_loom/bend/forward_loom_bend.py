"""Two causal westbound writes and stationary rereads on an 85/26 join."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.overview.hidden_tile import WORDS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


WEST = f"{0xC80A1FEBC9196DC314F83:085b}"
JOIN = "1011110"
START = -93
READS = ((0, 0), (6, -4), (10, 0), (10, -4), (16, -8), (20, -4))


def install(n, launch, *, label=0):
    """Set a single switch at 10(n+2)+2. A live pulse may carry either label."""
    if not isinstance(n, int) or n < 0 or launch not in (0, 1) or label not in (0, 1):
        raise ValueError("a nonnegative length and binary inputs are required")
    if label and not launch:
        raise ValueError("the quiet input has no extra label")
    tile = WORDS[0]
    sender = tile[:11] + str(int(launch)) + tile[12:]
    patch = JOIN + tile * (3*(n+2)-1) + WORDS[int(label)] + sender
    return Row(patch, -68*(n+2)-16, WEST, tile)


def gate(raw):
    """Exactly eight fixed samples from a row beginning at site -93."""
    return raw[:7] == "0000010" and raw[-65-START] == "0"


def alarm(raw):
    """The ninth sample is the actual readback, site -4."""
    return gate(raw) and raw[-4-START] == "1"


@dataclass(frozen=True)
class Result:
    backend: str
    start: int
    samples: str
    first: int | None
    controls: tuple


def replay(n, launch, backend="auto", *, controls=False, scalar=False, extra=0):
    row = install(n, launch)
    if extra < 0:
        raise ValueError("extra ticks must be nonnegative")
    start = 68*(n+2)+9
    final = start+20
    windows = [(t, START, 1-START) for t in range(final+extra+1)]
    runner, scans = sample(row, windows, backend)
    if scalar:
        for actual, expected in zip(row.cone(START, 0, final+extra), scans, strict=True):
            assert "".join(map(str, actual)) == expected
    first = next((t for t, line in enumerate(scans) if alarm(line)), None)
    assert first == (final if launch else None)
    assert scans[final-85][:7] == "0000010" and scans[final-85][-65-START] == "1"
    assert gate(scans[final])
    bits = "".join(scans[start+t][x-START] for t, x in READS)
    assert bits == ("000111" if launch else "111000")
    checks = []
    if controls:
        for delay, site in ((0, 0), (10, -4), (16, -8)):
            _, (line,) = sample(row, [(final, START, 1-START)], backend,
                                flip=(start+delay, site))
            assert gate(line) and alarm(line) == (not launch)
            checks.append((start+delay, site, alarm(line)))
    return Result(runner, start, bits, first, tuple(checks))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="?", type=int, default=3)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--scalar", action="store_true")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--extra", type=int, default=0)
    opts = parser.parse_args()
    for switch in (0, 1):
        print("Launch", switch, replay(opts.n, switch, opts.backend, controls=opts.controls,
                                       scalar=opts.scalar, extra=opts.extra))
