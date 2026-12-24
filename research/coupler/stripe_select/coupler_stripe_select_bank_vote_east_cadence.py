"""Exhaust every literal load on a fixed twentyfold cadence of native Rule 30 ticks."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east import encode, matches
from research.general.orbits.orbits import suffix
from research.general.rule30.rule30 import Row


EXAMPLE = "01111110001011"
PERIOD = 16384


@dataclass(frozen=True)
class Scan:
    time: int
    marker: int
    depth: int
    frame: str
    answers: str
    dates: tuple

    def block(self, depth, size):
        start = depth-self.depth
        end = start+size
        if start < 0 or end+2 > len(self.dates):
            raise AssertionError("block outside measured interval")
        bits = self.answers[start:end]
        flags = tuple(self.dates[k+2] == self.dates[k+1]+1 for k in range(start, end))
        return bits, flags


def scan(tick, frames, width, last):
    """Find the first failed moving pair and follow the actual guard path."""
    def read(t, d):
        if not (0 <= t < len(frames) and -1 <= d <= width):
            raise AssertionError("increase the sampled window")
        return int(frames[t][width-d])

    k = 0
    while read(k, 2*k) and read(k, 2*k-1):
        k += 1
    marker = 2*k-1+read(k, 2*k-1)
    if k < 8 or not read(0, marker) or any(read(0, d) for d in range(1, marker)):
        raise AssertionError("incorrect moving marker")
    depth = 2*k+1
    t = k+3+marker % 2
    bit = read(t, depth)
    if bit != 1-read(0, depth) or bit != read(1, depth):
        raise AssertionError("incorrect one-tick write")
    dates, bits = [tick+t], [bit]
    for d in range(depth, last):
        neighbor = read(t, d+1)
        while read(t, d-1):
            t += 1
        t += 1
        if read(t, d+1) != neighbor ^ bits[-1]:
            raise AssertionError("failed CNOT")
        dates.append(tick+t)
        bits.append(read(t, d+1))
    return Scan(tick, marker, depth, frames[0][:width][::-1],
                "".join(map(str, bits)), tuple(dates))


def observe(row, east, times, last, backend, width=72, horizon=128):
    windows = [(t+i, t+i-width, width+len(east)) for t in times for i in range(horizon)]
    engine, frames = suffix(row, windows, backend)
    readings = []
    for index, tick in enumerate(times):
        group = frames[index*horizon:(index+1)*horizon]
        if group[0][width-14:] != "0"*14+east:
            raise AssertionError("clock absent")
        readings.append(scan(tick, group, width, last))
    return engine, readings


def vary(rows, depth, size):
    """Each one-bit change must reverse its own answer and later wait."""
    for value, readings in enumerate(rows):
        for k in range(size):
            if (value >> k) & 1:
                continue
            for a, b in zip(readings[:-1], rows[value ^ (1 << k)][:-1]):
                i = depth-a.depth+k
                if (a.dates[:i+2] != b.dates[:i+2] or a.answers[:i] != b.answers[:i]
                        or a.answers[i] == b.answers[i]):
                    raise AssertionError("earlier dates or first differing answer")
                if a.block(depth, size)[1][k] == b.block(depth, size)[1][k]:
                    raise AssertionError("timing unchanged")
    for group in zip(*[r[:-1] for r in rows]):
        words, flags = zip(*(a.block(depth, size) for a in group))
        if len(set(words)) != 1 << size or len(set(flags)) != 1 << size:
            raise AssertionError("lost data")


def select(rows, depth, n):
    """Use one all-zero terminal prefix to define the comparison word."""
    blank = next(i for i, row in enumerate(rows) if row[-1].marker > depth+n)
    ref = rows[blank][-2].block(depth, n+1)[0]
    results = {}
    for value, row in enumerate(rows):
        prefix = row[-2].block(depth, n+1)[0]
        if prefix[n] == ref[n] or (value >> (n+1)) & 1:
            continue
        k = next(i for i in range(n+1) if ref[i] != prefix[i])
        receiver = row[-1]
        terminal = receiver.frame[depth+n+1]
        if (value ^ blank) % (2 << k) != 1 << k or receiver.marker != depth+k:
            raise AssertionError("wrong first mismatch")
        if receiver.depth != depth+2+2*(k//2):
            raise AssertionError("wrong address")
        if k == n and receiver.answers[0] == terminal:
            raise AssertionError("wrong terminal answer")
        results[(prefix[:n], terminal)] = receiver.marker
    if len(results) != 2 << n:
        raise AssertionError("incomplete word and terminal coverage")
    return ref[:n], results


def replay(pairs=1, backend="auto"):
    if pairs not in (1, 2):
        raise ValueError("finite replay supports one or two pairs")
    base = encode(EXAMPLE)
    _, first = matches(base, PERIOD, backend)
    if first != [PERIOD]:
        raise AssertionError("unexpected first clock")
    times = [PERIOD*20**i for i in range(pairs+2)]
    engine, origin = observe(base, base.data, times, 0, backend)
    depth, size = origin[-2].depth, 2*pairs+3
    rows = []
    for value in range(1 << size):
        load = format(value, f"0{size}b")+"0"*(depth-1)+base.data
        row = Row(load, -depth-size+1)
        _, scans = observe(row, base.data, times, depth+size+2, backend)
        for a, b in zip(scans[:-1], origin):
            if a.marker != b.marker or a.dates[-1] >= 3*a.time:
                raise AssertionError("changed selection or late delivery")
        rows.append(scans)
    vary(rows, depth, size)
    ref, results = select(rows, depth, 2*pairs)
    return engine, rows, ref, results


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--pairs", type=int, default=1, choices=(1, 2))
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, rows, ref, results = replay(args.pairs, args.backend)
    print(engine, len(rows), "initial loads")
    for group in zip(*[r[:-1] for r in rows]):
        print(group[0].time, "payload", group[0].depth, "latest", max(r.dates[-1] for r in group))
    print(rows[0][-1].time, "reference", ref, "cases", len(results),
          "markers", sorted(set(results.values())))


if __name__ == "__main__":
    main()
