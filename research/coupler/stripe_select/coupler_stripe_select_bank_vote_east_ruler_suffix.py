"""Verify the unread upper digits in live guards at each selected rank on one orbit."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east import encode
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_cadence import (
    EXAMPLE, PERIOD,
)
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_ruler import (
    code, first, rank,
)
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_ruler_block import (
    replay as blocks, transfer,
)
from research.general.orbits.orbits import suffix


@dataclass(frozen=True)
class Level:
    number: int
    depth: int
    taps: tuple
    reference: str
    controls: tuple
    destinations: tuple


def relay(phases, turns, flags, k, size):
    """All phase readings still encode exactly the upper digits."""
    for offset in range((1 << k)+1):
        for phase in phases:
            for series in phase.words, phase.flags:
                prefix = {series[m+offset][:k+1] for m in turns}
                if len(prefix) != 1:
                    raise AssertionError("changed lower digits")
                words = [series[m+offset][k+1:] for m in turns]
                code(words, size)
                transfer(words, flags, size)
                transfer(flags, words[1:], size)


def check(k, n, levels, phases, targets, spacing, probes):
    size = n-k-1
    turns = [m for m in range(len(targets)) if rank(m+1) == k]
    depth = targets[turns[0]].depth
    taps = tuple(levels[i]+1-depth for i in range(k+1, n))
    if min(taps) < 0:
        raise AssertionError("missing higher digit")
    flags, destinations = [], []
    for t, m in enumerate(turns):
        current = targets[m]
        future = targets[m+(1 << k)]
        earlier = targets[m+1:m+(1 << k)]
        if any(target.marker >= current.marker for target in earlier):
            raise AssertionError("intervening higher selection")
        if current.depth != depth or future.marker != levels[k+1+rank(t+1)]:
            raise AssertionError("wrong level")
        if future.time != current.time+(1 << k)*(len(phases)+1)*spacing:
            raise AssertionError("wrong spacing")
        row = []
        for index, tap in enumerate(taps):
            tick, after = current.dates[tap:tap+2]
            if after >= current.time+spacing:
                raise AssertionError("missed control deadline")
            if after == tick+1:
                bit = "1"
            else:
                bit = "0"
            marker = levels[k+1+index]
            probes.append((tick, tick-marker, "0" if bit == "1" else "1"))
            row.append(bit)
        flags.append("".join(row))
        destinations.append(future.marker)
    ref = code(flags, size)
    relay(phases, turns, flags, k, size)
    for t, m in enumerate(turns):
        future = targets[m+(1 << k)]
        if first(flags[t], ref) != min(size, rank(t+1)):
            raise AssertionError("incorrect first mismatch")
        for i in range(min(size, rank(t+1)+1)):
            mark = int(future.frame[levels[k+1+i]-1])
            if mark != int(flags[t][i] != ref[i]):
                raise AssertionError("sign mismatch at future candidate")
    return Level(k, depth, taps, ref, tuple(flags), tuple(destinations))


def replay(width=4, exponent=4, spacing=PERIOD, backend="auto"):
    if width < 2:
        raise ValueError("include at least one upper digit")
    engine, levels, phases, targets, _ = blocks(width, exponent, spacing, backend)
    probes = []
    rows = [check(k, width, levels, phases, targets, spacing, probes) for k in range(width-1)]
    probes.sort()
    _, physical = suffix(encode(EXAMPLE), [(t, i, 1) for t, i, _ in probes], backend)
    if physical != [b for _, _, b in probes]:
        raise AssertionError("a measured wait did not match its actual physical guard")
    return engine, rows, len(probes)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=4)
    parser.add_argument("--exponent", type=int, default=4)
    parser.add_argument("--spacing", type=int, default=PERIOD)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, rows, count = replay(args.width, args.exponent, args.spacing, args.backend)
    print(engine, count, "guards")
    for row in rows:
        print(row.number, row.depth, row.taps, row.reference, len(set(row.controls)),
              sorted(set(row.destinations)))


if __name__ == "__main__":
    main()
