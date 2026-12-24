"""Replay a sequence of deeper selectors and the eight literal assignments at its first step."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank_vote import seed
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_depth import TAG, check
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def loaded(depth, x, y, z):
    if depth < 17 or depth % 2 == 0:
        raise ValueError("select an odd depth of at least 17")
    return Row(f"{z}{y}{x}"+"0"*(depth-1)+seed(1, 1, 1).data, -depth-2)


@dataclass(frozen=True)
class Record:
    start: int
    depth: int
    marker: int
    old: int
    first: int
    second: int
    wait: int
    immediate: bool


@dataclass(frozen=True)
class Link:
    first: int
    second: int
    candidate: tuple[int, int]
    third: int
    next_marker: int
    next_depth: int
    written: int
    immediate: bool


def probe(row, starts, backend="auto"):
    width, horizon = 160, 64
    windows = []
    for s in starts:
        windows.append((s-2048+15, s-2048+16, 1))
        windows.extend((s+t, s+t-width, width+32) for t in range(horizon+1))
    engine, frames = sample(row, windows, backend)
    data = dict(zip(windows, frames))

    def frame(s):
        return data[s, s-width, width+32]

    def record(s):
        if frame(s)[width+3:] != TAG or frame(s)[width-14:width] != "0"*14:
            raise AssertionError("not a far decision")
        prior = data[s-2048+15, s-2048+16, 1]
        rays = [frame(s+t)[width-2*t-1:width-2*t+8] for t in range(horizon+1)]
        g = check(s, prior, frame(s)[:width+2], rays)
        i = width-g.depth
        begin = g.delay+3+g.side
        a, b = map(int, frame(s+begin)[i-1:i+1])
        if b != g.new or g.p != 1 or g.delay < 8:
            raise AssertionError("wrong source")
        for wait in range(5):
            u = s+begin+wait
            if frame(u)[i+1] == "0":
                out, guard = map(int, frame(u+1)[i-1:i+1])
                if out != a ^ b or u+1 >= s+s:
                    raise AssertionError("first handoff or deadline")
                return Record(s, g.depth, 2*g.delay-g.side, g.old, b, out, wait, not guard)
        raise AssertionError("first wait exceeded four ticks")

    def link(x, y):
        if x.marker >= y.marker or x.depth > y.depth:
            raise AssertionError("marker order")
        if x.depth == y.depth:
            if x.marker+1 != y.marker or y.marker % 2:
                raise AssertionError("invalid repeated slot")
            return None
        i, s = width-x.depth, y.start
        c, b, a = map(int, frame(s)[i-2:i+1])
        z = int(frame(s+1)[i-2])
        if z != c ^ (a | b) or (x.depth+2 == y.depth) != bool(a | b):
            raise AssertionError("OR selection")
        if (a | b) and (y.old != c or y.first != z):
            raise AssertionError("write did not reach next command")
        return Link(x.first, x.second, (a, b), c, y.marker, y.depth, y.first, y.immediate)

    records = [record(s) for s in starts]
    links = [link(x, y) for x, y in zip(records, records[1:])]
    if any(x.depth >= y.depth for x, y in zip(records, records[2:])):
        raise AssertionError("a slot was held for more than two ranks")
    return engine, records, links


def replay(rank=0, levels=2, backend="auto"):
    if rank < 0 or levels < 2:
        raise ValueError("supply a nonnegative rank and at least two levels")
    starts = [131072 << (rank+n) for n in range(levels)]
    engine, base, steps = probe(seed(1, 1, 1), starts, backend)
    if steps[0] is None:
        return engine, base, None, {}
    depth = base[0].depth
    trials = {(0, 0, 0): steps[0]}
    for bits in list(product(range(2), repeat=3))[1:]:
        _, rows, links = probe(loaded(depth, *bits), starts[:2], backend)
        if rows[0].depth != depth or links[0] is None:
            raise AssertionError("changed launch or cleared prefix")
        trials[bits] = links[0]
    table = {(v.first, v.second, v.third): v for v in trials.values()}
    if len(table) != 8:
        raise AssertionError("input independence")
    signs = {k[:2] for k, v in table.items() if v.candidate == (0, 0)}
    if len(signs) != 1:
        raise AssertionError("the null pair changed")
    p, q = signs.pop()
    for (a, b, c), v in table.items():
        signal = (a ^ p) | (b ^ q)
        if signal != (v.candidate[0] | v.candidate[1]):
            raise AssertionError("signed OR")
        if signal:
            other = table[a, b, 1-c]
            if v.written != 1-c or v.immediate == other.immediate:
                raise AssertionError("third bit or wait")
        elif (v.next_marker == depth+2) != bool(c):
            raise AssertionError("third bit did not select the next candidate")
    return engine, base, (p, q), trials


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rank", type=int, default=0)
    parser.add_argument("--levels", type=int, default=2)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, base, signs, trials = replay(args.rank, args.levels, args.backend)
    for row in base:
        print(engine, row)
    print("signs", signs if signs is not None else "slot repeated")
    for bits, row in trials.items():
        print(bits, row)


if __name__ == "__main__":
    main()
