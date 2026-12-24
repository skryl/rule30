"""Follow local flag contacts on the high vote seed, without a rank table."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank_vote import seed
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_depth import TAG
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_rise import loaded
from research.general.orbits.orbits import rays, sample


@dataclass(frozen=True)
class Event:
    launch: int
    contact: int
    arrival: int
    depth: int
    kind: str
    first: int
    second: int


def probe(row, through, backend="auto"):
    """Only a finite replay uses windows. Their start times come from raw word matches."""
    engine, matches = rays(row, TAG, through, backend, site=3)
    starts = [s for s in matches if s > 0]
    if not starts:
        return engine, [], []
    width, horizon = 160, 64
    windows = sorted((s+t, s+t-width, width+32) for s in starts for t in range(horizon+1))
    _, frames = sample(row, windows, backend)
    data = dict(zip(windows, frames))

    def cell(t, i):
        u = i-t+width
        if not 0 <= u < width+32:
            raise AssertionError("increase the sample width")
        return int(data[t, t-width, width+32][u])

    def capture(t, i, side):
        start = t+3+side
        first = cell(start, i+2)
        for d in range(5):
            if not cell(start+d, i+3+d):
                return first, cell(start+d+1, i+2+d)
        raise AssertionError("late second output")

    offset, side = -14, 0
    accepted, rejected = [], []
    previous_end = -1
    for s in starts:
        if any(cell(s, s-d) for d in (3, 5, 10, 12, 13)):
            continue
        if s <= previous_end:
            raise AssertionError("this finite replay expects disjoint flag windows")
        contact = None
        for u in range(horizon-8):
            t, i = s+u, s-u
            left, right = cell(t, i), cell(t, i+1)
            if contact is None and i+side == t+offset and right and (left or side):
                contact = t
            if left and right:
                continue
            previous_end = t+9
            if contact is None:
                rejected.append(s)
                break
            side = 1-right
            marker = i+side
            offset = marker-t
            first, second = capture(t, marker, side)
            kind = ("same", "next", "skip")[min(2, t-contact)]
            accepted.append(Event(s, contact, t, 2*u+1, kind, first, second))
            break
        else:
            raise AssertionError("increase the finite replay horizon")
    return engine, accepted, rejected


def replay(through=393216, backend="auto"):
    engine, events, rejected = probe(seed(1, 1, 1), through, backend)
    expected = []
    s = 131072
    while s <= through:
        expected.append(s)
        s *= 2
    if [event.launch for event in events] != expected:
        raise AssertionError("record contacts differ from doubling times")
    if sorted(expected+rejected) != list(range(131072, through+1, 131072)):
        raise AssertionError("missed clock")
    return engine, events, rejected


def trials(backend="auto"):
    _, events, _ = replay(262144, backend)
    cases = {}
    for bits in product(range(2), repeat=3):
        _, (a, b), rejected = probe(loaded(events[0].depth, *bits), events[1].launch, backend)
        if rejected or a.depth != events[0].depth:
            raise AssertionError("first contact changed")
        cases[bits] = (a, b)
    null = {(a.first, a.second) for a, b in cases.values() if b.kind == "skip"}
    if len(null) != 1:
        raise AssertionError("missing or ambiguous null pair")
    p, q = null.pop()
    for a, b in cases.values():
        if (b.kind == "next") != bool((a.first ^ p) | (a.second ^ q)):
            raise AssertionError("local verdict differs from signed OR")
    return cases


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=393216)
    parser.add_argument("--trials", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, events, rejected = replay(args.through, args.backend)
    print(engine, "rejected", rejected)
    for event in events:
        print(event)
    if args.trials:
        for bits, (a, b) in trials(args.backend).items():
            print(bits, (a.first, a.second), b.kind, b.depth)


if __name__ == "__main__":
    main()
