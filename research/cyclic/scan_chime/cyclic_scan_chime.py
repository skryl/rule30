"""Listen at site -4 for unequal populations of a growing cyclic tag walk."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_bell.crest_rise.compass_bell_crest_rise import MARK, P, seed
from research.hidden_tile.difference.hidden_tile_difference import MARKER, install, stop, twice
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary

SIGNAL = "000100111"


@dataclass(frozen=True)
class Report:
    engine: str
    first: int | None
    received: int | None
    spatial: int | None
    through: int


def prepare(walk):
    """A literal pair of 8280-site blocks per source step in the signed walk."""
    return install(twice(walk), len(walk))


def observe(word, k, *, backend="auto", extra=32):
    """General count unequal to k. The original nine spatial bits are a cross-check."""
    if not isinstance(extra, int) or extra < 0:
        raise ValueError("expected nonnegative extra ticks")
    row = install(word, k)
    end = stop(len(word), k)+23+extra
    engine, raw = sample(row, [(t, -11, 9) for t in range(end+1)], backend)
    if len(raw) != end+1:
        raise AssertionError("missing ticks")
    trace = "".join(f[7] for f in raw)
    i = trace.find(SIGNAL)
    first = None if i == -1 else i
    spatial = next((t for t, x in enumerate(raw) if x == MARKER), None)

    # Evaluate expected times only after collecting every tick of the orbit.
    h = word.count("1")
    if h < k:
        expected = 1223+7140*len(word)+1326*h
    elif h > k:
        expected = stop(len(word), k)+15
    else:
        expected = None
    if first != expected or spatial != (None if expected is None else expected+1):
        raise AssertionError((word, k, first, spatial, expected))
    return Report(engine, first, None if first is None else first+8, spatial, end)


def replay(walk, **kwargs):
    return observe(twice(binary(walk)), len(walk), **kwargs)


def marked_pass(walk, passes):
    """Direct cyclic tag simulation for short test inputs, independent of the installer."""
    tape, phase = seed(walk), 0
    for i in range(passes):
        for _ in range(len(tape)):
            if tape[0] == "1" and phase == MARK:
                return i
            tape = tape[1:] + (P.rules[phase] if tape[0] == "1" else "")
            phase = (phase+1) % len(P.rules)
    return None


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("walk", help="1 for a rising step and 0 for a falling step")
    cli.add_argument("--threshold", type=int, help="instead compare the raw word to a threshold")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    if args.threshold is None:
        print(replay(args.walk, backend=args.backend))
    else:
        print(observe(args.walk, args.threshold, backend=args.backend))
