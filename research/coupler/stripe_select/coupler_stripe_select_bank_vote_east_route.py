"""Replay first accepted scans and check the entire consumed history of trials."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east import (
    encode, matches, measure,
)
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_bridge import chain
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Route:
    scans: tuple
    consumed: tuple
    rejected: tuple


def family(sender, through):
    return range(4*sender, through+1, 16*sender)


def follow(row, first, through, backend, count=None):
    """No supplied receiver dates. Follow only the allowed family at each step."""
    (source,), _ = measure(row, [first], backend)
    scans, consumed, rejected = [source], [], []
    while count is None or len(scans) < count:
        for t in family(source.time, through):
            (receiver,), _ = measure(row, [t], backend)
            if receiver.depth <= source.depth:
                rejected.append(t)
                continue
            dates, answers = chain(row, source, receiver.depth-1, backend)
            if dates[-1] >= t:
                rejected.append(t)
                continue
            windows = [(s, s-receiver.depth, 3) for s in (t, t+1)]
            _, (old, new) = sample(row, windows, backend)
            if "1" not in old[1:] or new[0] == old[0] or int(new[0]) != receiver.first:
                raise AssertionError("failed physical write")
            scans.append(receiver)
            consumed.append((dates, answers))
            source = receiver
            break
        else:
            break
    return Route(tuple(scans), tuple(consumed), tuple(rejected))


def replay(word="01111", through=524288, backend="auto"):
    row = encode(word)
    engine, starts = matches(row, through, backend)
    if not starts:
        raise ValueError("increase --through for this word")
    itinerary = follow(row, starts[0], through, backend)
    if any(s.time not in starts for s in itinerary.scans):
        raise AssertionError("lost the clock")
    return engine, itinerary


def trials(word, itinerary, backend="auto", extra=0):
    if len(itinerary.scans) < 2:
        raise ValueError("increase --through to reach a new slot")
    base = encode(word)
    first = itinerary.scans[0].time
    p, q = itinerary.scans[-2:]
    times, answers = itinerary.consumed[-1]
    last = q.depth-2
    table = {}
    for bits in product("01", repeat=3):
        row = Row("".join(bits)+"0"*(last-1)+base.data, -q.depth)
        actual = follow(row, first, q.time+extra, backend, len(itinerary.scans))
        if len(actual.scans) != len(itinerary.scans):
            raise AssertionError("increase --extra for a later trial acceptance")
        for before, after in zip(itinerary.scans[:-1], actual.scans[:-1]):
            if (before.time, before.marker) != (after.time, after.marker):
                raise AssertionError("changed earlier selection")
        if actual.consumed[:-1] != itinerary.consumed[:-1]:
            raise AssertionError("changed previously consumed answers")
        u, v = actual.scans[-2:]
        if v.time < q.time:
            raise AssertionError("accepted prematurely")
        dates, values = chain(row, u, q.depth-1, backend)
        if dates != times or values[:-2] != answers[:-2]:
            raise AssertionError("changed handoff history")
        windows = [(s, s-q.depth, 3) for s in (q.time, q.time+1)]
        _, (old, new) = sample(row, windows, backend)
        flag = "1" in old[1:]
        if int(new[0]) != int(old[0]) ^ flag:
            raise AssertionError("wrong candidate write")
        if flag:
            if v.time != q.time or v.depth != q.depth or int(new[0]) != v.first:
                raise AssertionError("enabled candidate")
        elif v.depth <= q.depth:
            raise AssertionError("failed to skip")
        table[(values[-2:], old[0])] = v.depth
    null = {pair for (pair, _), depth in table.items() if depth != q.depth}
    if len(table) != 8 or len(null) != 1:
        raise AssertionError("signed OR or input independence failed")
    # The earlier launch history even survives a change of the current payload.
    changed = Row("1"+"0"*(p.depth-1)+base.data, -p.depth)
    other = follow(changed, first, p.time, backend)
    if other.consumed != itinerary.consumed[:-1] or other.scans[-1].first == p.first:
        raise AssertionError("current answer failed to reverse")
    return table


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--word", default="01111")
    parser.add_argument("--through", type=int, default=524288)
    parser.add_argument("--trials", action="store_true")
    parser.add_argument("--extra", type=int, default=0, help="additional ticks for skipped trials")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, route = replay(args.word, args.through, args.backend)
    print(engine, args.word, route)
    if args.trials:
        print(trials(args.word, route, args.backend, args.extra))


if __name__ == "__main__":
    main()
