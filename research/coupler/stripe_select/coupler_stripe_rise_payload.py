"""Check a scan reply, the next write and the orientation-specific alarm."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.coupler.stripe_select import coupler_stripe_select_bank_vote_rise as rise
from research.coupler.stripe_select import coupler_stripe_rise_stop as stop
from research.coupler.stripe_select.coupler_stripe_rise_offset import (
    BASE, PERIOD, require_runner,
)


@dataclass(frozen=True)
class Result:
    cells: tuple[int, int, int]
    logical: tuple[int, int, int]
    marker: int
    payload: int
    output: int
    reports: tuple[tuple[int, int], ...]


def slot(marker, following):
    if marker < 15 or following <= marker:
        raise ValueError("supply strictly advancing markers at depths of at least 15")
    address = marker+1+marker%2
    if address >= following:
        raise ValueError("the data slot is not a gap at this rank")
    return address


def trials(rank=0, backend="auto"):
    if rank < 0:
        raise ValueError("rank must be nonnegative")
    require_runner(backend)
    p = PERIOD << rank
    engine, (first, second), _ = rise.probe(BASE, [p, 2*p], backend)
    address = slot(first.marker, second.marker)
    if first.depth != address:
        raise AssertionError("unexpected physical payload")
    polarity = first.first
    alarm = 4*p+(address+1)//2
    table = {}
    for bits in product(range(2), repeat=3):
        row = rise.loaded(address, *bits)
        _, (sender, receiver), (branch,) = rise.probe(row, [p, 2*p], backend)
        if branch is None or sender.depth != address:
            raise AssertionError(("no advancing branch", bits))
        result = sender.first ^ polarity
        if result != bits[0] or branch.candidate[0] != result:
            raise AssertionError(("wrong transported reply", bits))
        if (receiver.marker == address) != bool(result):
            raise AssertionError(("wrong marker", bits))
        if result and (receiver.depth != address+2 or receiver.first != 1-branch.third):
            raise AssertionError(("wrong following write", bits))
        _, events = stop.replay(row, 4 << rank, backend=backend)
        reports = tuple((v.tick, v.marker) for v in events if v.alarm)
        if ((alarm, address) in reports) != bool(result):
            raise AssertionError(("wrong orientation-specific report", bits, reports))
        if result and reports[0] != (alarm, address):
            raise AssertionError(("unexpected earlier report", bits, reports))
        if not any(bits) and reports:
            raise AssertionError("false positive on seed")
        logical = (sender.first, sender.second, branch.third)
        table[logical] = Result(bits, logical, receiver.marker, receiver.depth,
                                receiver.first, reports)
    if len(table) != 8:
        raise AssertionError("the three operands are not independent")
    return engine, p, address, polarity, alarm, table


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rank", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    options = parser.parse_args()
    engine, start, pin, sign, date, cases = trials(options.rank, options.backend)
    print(engine, "launch", start, "data depth", pin, "polarity", sign, "report tick", date)
    for _, case in sorted(cases.items()):
        print(case)
