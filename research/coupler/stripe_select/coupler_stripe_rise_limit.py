"""Forecast all report ticks from the eventual record and the seed ranks."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.coupler.stripe_select.coupler_stripe_rise_offset import (
    BASE, PERIOD, depth, frames, patch,
)
from research.coupler.stripe_select.coupler_stripe_rise_stop import replay


def ranks(count, width=64):
    """Return the original marker depths at powers of two through count."""
    if count < 1 or width < 16:
        raise ValueError("supply a positive clock count and enough western cells")
    data = frames(BASE, count, width)
    result = [depth(data[1 << m], width) for m in range(count.bit_length())]
    if None in result:
        raise AssertionError("increase the sample width")
    if any(y <= x for x, y in zip(result, result[1:])):
        raise AssertionError("non-increasing seed ranks")
    if any(z == x+2 for x, z in zip(result, result[2:])):
        raise AssertionError("two adjacent one-cell advances")
    return result


@dataclass(frozen=True)
class Schedule:
    marker: int
    first: int
    stride: int

    def alarms(self, count):
        return [n*PERIOD+(self.marker+1)//2
                for n in range(self.first+self.stride, count+1, self.stride)]


def schedule(table, marker, first):
    """An off-rank marker is the final record. Its first tie follows one stride later."""
    if marker < 15 or first < 1 or marker in table:
        raise ValueError("expected a positive first visit to a gap in the seed ranks")
    n = next((m for m, d in enumerate(table) if marker < d), None)
    if n is None:
        raise ValueError("supply at least one deeper seed rank")
    if first > 1 << n:
        raise ValueError("the first occurrence is outside one period")
    return Schedule(marker, first, 1 << n)


def verify(count=16, backend="auto"):
    if count < 16:
        raise ValueError("the latest example needs at least 16 launches")
    table = ranks(count)
    cases = []
    for edits in ((15,), (17,), (18,), (18, 19), (20,), (20, 21, 23)):
        engine, events = replay(patch(*edits), count, backend=backend)
        records = [v for v in events if not v.alarm]
        reports = [v.tick for v in events if v.alarm]
        if not reports or any(v.marker != records[-1].marker for v in events if v.alarm):
            raise AssertionError(("missing or premature tie", edits))
        prediction = schedule(table, records[-1].marker, records[-1].launch//PERIOD)
        if prediction.alarms(count) != reports:
            raise AssertionError(("incorrect report dates", edits, prediction, reports))
        if edits[0] not in table and (edits[0] != prediction.marker or
                                      prediction.stride != prediction.first):
            raise AssertionError(("wrong gap setting", edits))
        cases.append((engine, edits, prediction, reports))
    return table, cases


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=16)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    table, cases = verify(args.count, args.backend)
    print("seed depths", table)
    for result in cases:
        print(*result)
