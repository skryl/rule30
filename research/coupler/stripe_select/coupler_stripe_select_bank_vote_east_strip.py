"""Check the left boundary strip and use actual highs to bound each handoff."""

from argparse import ArgumentParser
from functools import reduce
from operator import or_

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east import (
    encode, measure,
)
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_bridge import chain
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_route import replay
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def bounds(m):
    p = 1 << m
    return m+2*p+1, p-1+2*p*p+(m+2*p)+1


def periodic_bits(block, size):
    """Alternating runs of zeroes and ones, one lane per input word."""
    word = ((1 << block)-1) << block
    span = 2*block
    while span < size:
        word |= word << span
        span *= 2
    return word


def exhaustive(m, extra=32):
    """Test all initial prefixes through the strip width in parallel."""
    if not 0 <= m <= 3 or extra < 0:
        raise ValueError("use m from zero to three and a nonnegative duration")
    width, ticks = bounds(m)
    count = 1 << width
    mask = (1 << count)-1
    cells = [mask]+[periodic_bits(1 << i, count) for i in range(width)]
    last_blank = None
    for t in range(ticks+extra+1):
        if reduce(or_, cells[m:]) != mask:
            last_blank = t
            if t >= ticks:
                raise AssertionError("late blank strip")
        # In the left-moving frame, the eastern continuation never enters.
        left, center = 0, 0
        for i, right in enumerate(cells):
            cells[i] = left ^ (center | right)
            left, center = center, right
    return count, ticks, last_blank


def check(base, row, source, count, backend):
    """Compare with left-moving samples on the independent blank-west seed."""
    if count <= 0:
        raise ValueError("positive number of transfers required")
    dates, _ = chain(row, source, source.depth+count, backend, 10*count+64)
    start = dates[0]
    reference = []
    for t in dates[:-1]:
        elapsed = t-source.time
        index = 11+2*(t-start)
        reference.append((elapsed, index-elapsed, len(base.data)+source.depth))
    _, strips = sample(base, reference, backend)
    probes, delays = [], []
    for n, (t, bits) in enumerate(zip(dates, strips)):
        elapsed = t-source.time
        index = 11+2*(t-start)+bits.index("1")
        pos = t+index-2*elapsed
        probes.append((t, pos, 1))
        guard = t-source.depth-n+1
        wait = dates[n+1]-t-1
        if not (pos > guard and 0 <= wait <= pos-guard):
            raise AssertionError("guard held past the nearest high")
        delays.append(wait)
    _, real = sample(row, probes, backend)
    if real != ["1"]*len(probes):
        raise AssertionError("left boundary high missing at the actual gate")
    return dates[-1]-start, max(delays)


def guards(word="01111", through=524288, count=32, backend="auto"):
    base = encode(word)
    engine, route = replay(word, through, backend)
    results = []
    for source in route.scans:
        data = "11010101"*4
        changed = Row(data+"0"*(source.depth-1)+base.data, -source.depth-len(data)+1)
        (other,), _ = measure(changed, [source.time], backend)
        if other.marker != source.marker:
            raise AssertionError("sender moved")
        results.append((source.depth, check(base, base, source, count, backend),
                        check(base, changed, other, count, backend)))
    return engine, results


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--word", default="01111")
    parser.add_argument("--through", type=int, default=524288)
    parser.add_argument("--count", type=int, default=32)
    parser.add_argument("--full", action="store_true", help="also check 2^20 boundary prefixes")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for m in range(4 if args.full else 3):
        print("strip", m, "inputs, bound, last blank", exhaustive(m))
    print("depth, (lag, max wait), same after edit")
    print(guards(args.word, args.through, args.count, args.backend))


if __name__ == "__main__":
    main()
