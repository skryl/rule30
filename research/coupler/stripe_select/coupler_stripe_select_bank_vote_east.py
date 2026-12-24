"""Replay the increasing scan records of a finite eastern input."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank_vote import seed
from research.general.orbits.orbits import rays, sample
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Event:
    time: int
    marker: int
    depth: int
    first: int
    second: int
    wait: int


def encode(word):
    if set(word)-{"0", "1"}:
        raise ValueError("supply a binary word in increasing site order")
    return Row(seed(1, 1, 1).data+word+"1")


def matches(row, through, backend):
    tag = "0"*14+row.data
    # The native word matcher accepts up to 64 cells. Recheck the entire word.
    engine, dates = rays(row, tag[:64], through, backend, site=-14)
    dates = [t for t in dates if t > 0 and t % 32 == 0]
    if not dates:
        return engine, []
    _, windows = sample(row, [(t, t-14, len(tag)) for t in dates], backend)
    return engine, [t for t, frame in zip(dates, windows) if frame == tag]


def measure(row, starts, backend, width=192, horizon=72):
    """Inspect the actual pair, fetched bit and guard up to the first handoff."""
    windows = [(s+t, s+t-width, width+32) for s in starts for t in range(horizon)]
    _, cells = sample(row, sorted(windows), backend)
    data = {t: raw for (t, _, _), raw in zip(sorted(windows), cells)}

    def read(t, depth):
        if not -31 <= depth <= width:
            raise AssertionError("increase the sample width")
        return int(data[t][width-depth])

    def event(s):
        for k in range(horizon-10):
            if not (read(s+k, 2*k) and read(s+k, 2*k-1)):
                break
            if k >= 2 and read(s+k, 2*k-3) != 1-(k % 2):
                raise AssertionError("operand not retained")
        else:
            raise AssertionError("increase the sample horizon")
        marker = 2*k-1+read(s+k, 2*k-1)
        if k < 8 or read(s, marker) != 1 or any(read(s, d) for d in range(1, marker)):
            raise AssertionError("incorrect address")
        depth = 2*k+1
        old = read(s, depth)
        if read(s+k, depth) != old ^ (k % 2):
            raise AssertionError("incorrect fetch")
        t = s+k+3+(marker % 2)
        first, neighbor = read(t, depth), read(t, depth+1)
        if first != 1-old:
            raise AssertionError("failed to write the complement")
        wait = next(u for u in range(5) if not read(t+u, depth-1))
        second = read(t+wait+1, depth+1)
        if second != first ^ neighbor:
            raise AssertionError("incorrect CNOT")
        return Event(s, marker, depth, first, second, wait)

    def link(a, b):
        if a.depth == b.depth:
            if a.marker+1 != b.marker or b.marker % 2:
                raise AssertionError("bad repeat")
            return None
        i, t = a.depth, b.time
        x, y, z = (read(t, i+j) for j in range(3))
        if read(t+1, i+2) != z ^ (x | y):
            raise AssertionError("incorrect candidate write")
        if b.depth < i or (b.depth == i+2) != bool(x | y):
            raise AssertionError("incorrect selection")
        if (x | y) and b.first != 1-z:
            raise AssertionError("receiver mismatch")
        return (a.first, a.second, z), (x | y)

    events = [event(s) for s in starts]
    return events, link


def replay(word="01111", through=524288, backend="auto"):
    row = encode(word)
    engine, times = matches(row, through, backend)
    if not times:
        raise ValueError("increase --through for this word")
    if times != list(range(times[0], through+1, times[0])):
        raise AssertionError("nonperiodic clock")
    scans, link = measure(row, times, backend)
    selected = []
    for scan in scans:
        if not selected or scan.marker > selected[-1].marker:
            selected.append(scan)
    expected = list(times[0] << m for m in range(len(selected)))
    if [v.time for v in selected] != expected or expected[-1]*2 <= through:
        raise AssertionError("record times differ from the doubling sequence")
    for x, y in zip(selected, selected[1:]):
        link(x, y)
    if any(x.depth >= z.depth for x, z in zip(selected, selected[2:])):
        raise AssertionError("no progress after two records")
    return engine, scans, selected


def trials(word="01111", backend="auto", through=262144):
    row = encode(word)
    _, _, visits = replay(word, through, backend)
    pairs = ((a, b) for a, b in zip(visits, visits[1:]) if a.depth < b.depth)
    point = next(pairs, None)
    if point is None:
        raise ValueError("increase --through to reach an advancing step")
    a, b = point
    table = {}
    for bits in product("01", repeat=3):
        raw = "".join(bits)+"0"*(a.depth-1)+row.data
        initial = Row(raw, -a.depth-2)
        (u, v), link = measure(initial, [a.time, b.time], backend)
        if u.marker != a.marker:
            raise AssertionError("selected address changed")
        key, value = link(u, v)
        table[key] = value
    if len(table) != 8:
        raise AssertionError("independence")
    nulls = {(v, w) for (v, w, _), t in table.items() if not t}
    if len(nulls) != 1:
        raise AssertionError("signed OR failed")
    p, q = nulls.pop()
    if any(t != (v ^ p) | (w ^ q) for (v, w, _), t in table.items()):
        raise AssertionError("wrong signs")
    return a.time, p, q


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--word", default="01111")
    parser.add_argument("--through", type=int, default=524288)
    parser.add_argument("--trials", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, scans, records = replay(args.word, args.through, args.backend)
    print(engine, "word", args.word, "clock returns", len(scans))
    for r in records:
        print(r)
    if args.trials:
        print("first advancing time and signs", trials(args.word, args.backend, args.through))


if __name__ == "__main__":
    main()
