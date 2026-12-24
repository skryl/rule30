"""Verify ordered relays, invert the answer words and vary both timing choices."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east import (
    Event, encode, matches, measure,
)
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_bridge import chain
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_index import lead, prefix
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_route import family
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Link:
    sender: Event
    receiver: Event
    first_dates: tuple
    second_dates: tuple
    sent: str
    received: str
    immediate: tuple


def convert(head, mask, old, new, word):
    """Reconstruct an initial interval from answers, then read the same interval."""
    a, b = head
    out, initial = [], []
    for index, bit in enumerate(word):
        column = prefix(a, b, mask)
        load = int(bit) ^ ((column >> old) & 1)
        initial.append(str(load))
        if load:
            column ^= mask
        out.append(str((column >> new) & 1))
        if index+1 < len(word):
            start = (~a & mask) >> old
            end = (~a & mask) >> new
            if not start or not end:
                raise AssertionError("insufficient converter horizon")
            old += (start & -start).bit_length()
            new += (end & -end).bit_length()
        a, b = column, a
    return "".join(out), "".join(initial)


def check(base, link):
    q = link.receiver
    mask = (1 << (link.second_dates[-1]+1))-1
    head = lead("0"*(q.depth-1)+base.data, mask)
    t, u = link.first_dates[0], link.second_dates[0]
    newer, first = convert(head, mask, t, u, link.sent)
    older, second = convert(head, mask, u, t, link.received)
    if newer != link.received or older != link.sent or first != second:
        raise AssertionError("representations disagree")
    return first


def observe(row, start, through, wide, backend):
    (p,), _ = measure(row, [start], backend)
    links = []
    while True:
        for t in family(p.time, through):
            (q,), _ = measure(row, [t], backend)
            if q.depth <= p.depth:
                continue
            width = 2+(q.depth//2 if wide else 0)
            last = q.depth+width-1
            horizon = 128+10*(last-p.depth)
            dates, word = chain(row, p, last, backend, horizon)
            if dates[-1] >= q.time:
                continue
            times, answers = chain(row, q, last+2, backend, horizon)
            flags = times[-2]-times[-3] == 1, times[-1]-times[-2] == 1
            gap = q.depth-p.depth
            received = answers[:width]
            if links and links[-1].second_dates[-1] >= q.time:
                raise AssertionError("new waits not completed before next launch")
            links.append(Link(p, q, dates[gap:], times, word[gap:], received, flags))
            p = q
            break
        else:
            return links


def replay(word="01111", through=524288, wide=True, backend="auto"):
    base = encode(word)
    engine, starts = matches(base, through, backend)
    if not starts:
        raise ValueError("increase --through to include the first clock")
    links = observe(base, starts[0], through, wide, backend)
    for link in links:
        if check(base, link) != "0"*len(link.sent):
            raise AssertionError("blank-west data not recovered")
    return engine, links


def trials(word, links, wide=True, backend="auto"):
    if not links:
        raise ValueError("increase --through to reach a selection")
    base = encode(word)
    link = links[-1]
    depth = link.receiver.depth+len(link.sent)-2
    options = {}
    for x, y in product("01", repeat=2):
        row = Row(y+x+"0"*(depth-1)+base.data, -depth-1)
        path = observe(row, links[0].sender.time, link.receiver.time, wide, backend)
        if len(path) != len(links):
            raise AssertionError("selected path changed")
        for first, second in zip(path, links):
            if (first.receiver.time, first.receiver.marker) != (
                    second.receiver.time, second.receiver.marker):
                raise AssertionError("address changed")
        actual = path[-1]
        if check(base, actual) != "0"*(len(actual.sent)-2)+x+y:
            raise AssertionError("could not recover the two literal inputs")
        if (actual.first_dates != link.first_dates
                or actual.second_dates[:-2] != link.second_dates[:-2]
                or actual.sent[:-2] != link.sent[:-2] or actual.received[:-2] != link.received[:-2]):
            raise AssertionError("prefix or pair dates changed")
        options[actual.sent[-2:]] = actual.received[-2:], actual.immediate
    if len(options) != 4 or len({v for v, _ in options.values()}) != 4:
        raise AssertionError("missing pair")
    if len({v for _, v in options.values()}) != 4:
        raise AssertionError("timings not independent")
    return options


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--word", default="01111")
    parser.add_argument("--through", type=int, default=524288)
    parser.add_argument("--short", action="store_true")
    parser.add_argument("--trials", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, links = replay(args.word, args.through, not args.short, args.backend)
    print(engine)
    for link in links:
        print(link)
    if args.trials:
        print(trials(args.word, links, not args.short, args.backend))


if __name__ == "__main__":
    main()
