"""Check code transfer at every intervening launch before a repeated Rule 30 selector."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east import encode
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_cadence import (
    EXAMPLE, PERIOD, observe,
)
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_ruler import (
    code, first, positions, rank, signals,
)


@dataclass(frozen=True)
class Phase:
    index: int
    depth: int
    words: tuple
    flags: tuple
    answer_ref: str
    timing_ref: str


def transfer(a, b, n):
    """Check that a prefix of either code determines the same prefix of the other."""
    for k in range(1, n+1):
        if len({(x[:k], y[:k]) for x, y in zip(a, b)}) != 1 << k:
            raise AssertionError("inconsistent prefix conversion")


def phase(index, group, targets, markers, spacing, n):
    if any(a.depth != group[0].depth or a.dates[-1] >= a.time+spacing for a in group):
        raise AssertionError("phase changed or missed deadline")
    words, flags = zip(*(signals(a, markers[:n]) for a in group))
    ref = code(words, n)
    immediate = code(flags, n)
    for m, (word, waits, target) in enumerate(zip(words, flags, targets)):
        k = rank(m+1)
        if first(word, ref) != min(k, n) or first(waits, immediate) != min(k, n):
            raise AssertionError("wrong destination")
        for i in range(min(k+1, n)):
            cell = int(target.frame[markers[i]-1])
            if cell != int(word[i] != ref[i]) or cell != int(waits[i] != immediate[i]):
                raise AssertionError("marker mismatch")
    return Phase(index, group[0].depth, words, flags, ref, immediate)


def replay(width=4, exponent=4, spacing=PERIOD, backend="auto"):
    if width < 1 or exponent < 0 or spacing <= 0 or spacing % (2*PERIOD) != PERIOD:
        raise ValueError("use positive width, nonnegative exponent and odd clock multiplier")
    length = 2 << exponent
    base = encode(EXAMPLE)
    markers = positions(base, spacing << exponent, width+2, backend)
    clocks = [spacing*i for i in range(1, length*(2 << width)+1)]
    engine, scans = observe(base, base.data, clocks, markers[width]+5, backend, width=96)
    targets = scans[length-1::length]
    for m, target in enumerate(targets):
        if target.marker != markers[rank(m+1)]:
            raise AssertionError("target marker outside predicted level")
    if scans[length//2-1].depth > markers[0]:
        raise ValueError("choose a doubling that advances the payload")
    phases = [phase(i, scans[i-1::length], targets, markers, spacing, width)
              for i in range(1, length)]
    standard = phases[0].words
    for data in phases:
        for series in data.words, data.flags:
            transfer(standard, series, width)
            transfer(standard, series[1:], width)
    return engine, markers, phases, targets, scans


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=4)
    parser.add_argument("--exponent", type=int, default=4)
    parser.add_argument("--spacing", type=int, default=PERIOD)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, markers, phases, targets, scans = replay(
        args.width, args.exponent, args.spacing, args.backend)
    print(engine, len(scans), "scans through", scans[-1].time)
    print(len(phases), "readings per block at payloads", sorted({p.depth for p in phases}))
    print(len(targets), "blocks, marker depths", markers)
    for p in phases:
        if p.index & (p.index-1) == 0:
            print(p.index, p.depth, p.answer_ref, p.timing_ref, *p.words[:4])


if __name__ == "__main__":
    main()
