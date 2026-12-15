"""Explore the left-ray reduction in Rule30/PrizeBoundary.lean.

The window search reproduces the sharp finite bound checked in Lean.
The hit and alternate searches explore necessary conditions for an
eventually alternating center. They have finite limits.

    python3 prize_boundary.py window
    python3 prize_boundary.py hit --bits 20 --ticks 64
    python3 prize_boundary.py alternate --pairs 48 --extra 32 --width 11

A bound of m pairs covers *all* positive initial left rays below 2^(2m).
The right-ray model includes every true trajectory and allows arbitrary
new exterior bits. A survivor need not be a realizable Rule 30 orbit.
"""

import argparse
from dataclasses import dataclass

from prize_gaps import accepts_response, response_prefixes


def advance(z: int) -> int:
    """One autonomous update, with bit zero nearest the center."""
    return (z >> 1) ^ (z | (z << 1))


def decode(heads: int, size: int) -> int:
    """Invert a parity trace in chronological order, earliest sample at bit 0.

    With h the temporal word of a column and r its right neighbor, the
    previous column to the left has temporal word (h >> 1) XOR (h OR r).
    Its last bit is unknown, so recover one fewer initial bit per step.
    """
    if heads < 0 or size < 0:
        raise ValueError("expected a nonnegative trace and size")
    right = result = 0
    for j in range(size):
        result |= (heads & 1) << j
        heads, right = (heads >> 1) ^ (heads | right), heads
    return result


def from_response(word: str) -> int:
    """A low-tick right response q prescribes left samples (1-q, 1)."""
    if not word or set(word) - {"0", "1"}:
        raise ValueError("expected a nonempty binary response")
    # Most significant bit first for int(). A 1 separates even samples.
    heads = int("1" + "1".join(word[::-1].translate(_FLIP)), 2)
    return decode(heads, 2 * len(word))


_FLIP = str.maketrans("01", "10")


@dataclass(frozen=True)
class WindowReport:
    samples: int
    prefixes: int
    minimum: int
    response: str


def check_window(pairs: int = 20, width: int = 7) -> WindowReport:
    """Bound the left 2*pairs sites for 2*pairs+1 alternating samples.

    The computed minimum is a lower bound. At the defaults the matching
    finite witness in Lean proves that this bound is sharp.
    """
    if pairs < 1 or width < 1:
        raise ValueError("expected positive pairs and width")
    best = None
    total = 0
    for word in response_prefixes(pairs, width):
        total += 1
        value = from_response(word)
        if best is None or value < best[0]:
            best = (value, word)
    if best is None:
        raise ValueError("empty response language")
    return WindowReport(2 * pairs + 1, total, *best)


@dataclass(frozen=True)
class HitReport:
    checked: int
    latest: int | None
    witness: int | None
    first_survivor: int | None


def check_hits(bits: int, ticks: int) -> HitReport:
    """Check all 0 < z < 2^bits for a multiple of four by tick ticks.

    Stop at the first survivor, reporting only the tested range.
    """
    if bits < 1 or ticks < 0:
        raise ValueError("expected positive bits and nonnegative ticks")
    latest = witness = None
    for start in range(1, 1 << bits):
        z = start
        for t in range(ticks + 1):
            if z % 4 == 0:
                if latest is None or t > latest:
                    latest, witness = t, start
                break
            z = advance(z)
        else:
            return HitReport(start, latest, witness, start)
    return HitReport((1 << bits) - 1, latest, witness, None)


@dataclass(frozen=True)
class AlternationReport:
    bits: int
    pairs_tested: int
    prefixes: int
    odd_tick_survivors: int
    survivors: int
    first_survivor: int | None


def check_alternation(pairs: int, extra: int, width: int = 7) -> AlternationReport:
    """Cover all positive rays shorter than or equal to 2*pairs bits.

    Phase.left fixes the entire first 2*pairs parity trace from an admissible
    right word. By decode_orbit there is only one possible integer of this
    width per word, including integers with leading zeroes. Run those rays
    forward for extra low/high pairs and recheck the full right word.
    """
    if pairs < 1 or extra < 0 or width < 1:
        raise ValueError("expected positive pairs and width, nonnegative extra")
    bits = 2 * pairs
    prefixes = odd = survivors = 0
    first = None
    for word in response_prefixes(pairs, width):
        prefixes += 1
        start = from_response(word)
        z = start
        for _ in range(bits):
            z = advance(z)
        suffix = []
        for _ in range(extra):
            suffix.append("0" if z & 1 else "1")
            z = advance(z)
            if not z & 1:
                break
            z = advance(z)
        else:
            odd += 1
            if accepts_response(word + "".join(suffix), width):
                survivors += 1
                if first is None:
                    first = start
    return AlternationReport(bits, pairs + extra, prefixes, odd, survivors, first)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode", required=True)
    window = sub.add_parser("window", help="bound a spatial word under finite alternation")
    window.add_argument("--pairs", type=int, default=20)
    window.add_argument("--width", type=int, default=7)
    hit = sub.add_parser("hit", help="check for residue zero modulo four")
    hit.add_argument("--bits", type=int, default=20)
    hit.add_argument("--ticks", type=int, default=64)
    alt = sub.add_parser("alternate", help="filter by the right response language")
    alt.add_argument("--pairs", type=int, default=32)
    alt.add_argument("--extra", type=int, default=24)
    alt.add_argument("--width", type=int, default=9)
    args = parser.parse_args()
    try:
        if args.mode == "window":
            print(check_window(args.pairs, args.width))
        elif args.mode == "hit":
            print(check_hits(args.bits, args.ticks))
        else:
            print(check_alternation(args.pairs, args.extra, args.width))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
