"""Follow the first upper controller on two rows differing at just site zero."""

from argparse import ArgumentParser

from research.coupler.stripe_quartet.coupler_stripe_quartet_carry import signature, split
from research.coupler.stripe_quartet.coupler_stripe_quartet_signal import pulse
from research.coupler.stripe_switch.coupler_stripe_switch import entries
from research.general.orbits.orbits import sample


def decode(data, changes=False):
    """Read one target cycle. Return the first decision and distance to its clock."""
    size = len(data)
    if size < 28 or size % 14 or (size//14) & (size//14-1):
        raise ValueError("expected a period of 14 times a positive power of two")
    mask = (1 << size)-1

    def rotate(word, d):
        return (word >> d) | ((word << (size-d)) & mask)

    # Starting columns are the recovered input and its low western neighbor.
    east, west = pulse(data, changes), 0
    first = east, west
    bound = 1
    steps = 0
    while east != rotate(east, 7) or west != rotate(west, 7):
        mark = east
        east, west = west, rotate(east, 1) ^ (east | west)
        steps += 1
        if (east, west) == first:
            raise ValueError("no seven-tick return")
        if steps == bound:
            first = east, west
            bound *= 2
    if steps < 2 or rotate(mark, 7) != mask ^ mark or east:
        raise ValueError("missing guarded clock")
    # Control 82 has no adjacent highs. Control 19 has two.
    def phases(word):
        stream = sum(word << j for j in range(0, size, 7))
        return {rotate(stream, n) for n in range(7)}

    if west not in phases(19) | phases(82):
        raise ValueError("unknown switch control")
    return int(west in phases(82)), steps-1


NEAR = 49973
FAR = 24179
PERIOD = 28


def histories(row, sites, date, backend):
    """Native forward evolution. Test the first two prefix differences and four local writes."""
    width = sites[-1]+1
    counts = 4*PERIOD+2
    windows = [(date, -date, width), (date+7, -date-7, width),
               (date+14, -date-14, width)]
    for tick in range(date, date+counts):
        windows.extend((tick, k+6-tick, 4) for k in sites)
    windows.sort()
    name, data = sample(row, windows, backend)
    start, half, end = [s for s in data if len(s) == width]

    def difference(other):
        return next(i for i, (a, b) in enumerate(zip(start, other)) if a != b)

    table = [tuple(map(int, s)) for s in data if len(s) == 4]
    columns = [table[i::len(sites)] for i in range(len(sites))]
    for trace in columns:
        for (u, v, q, r), after in zip(trace, trace[1:]):
            if (u ^ (v | q), v ^ (q | r)) != after[2:]:
                raise AssertionError("bad physical write")
    return name, (difference(half), difference(end)), columns


def examine(trace, expected, gap):
    if trace[PERIOD:] != trace[:-PERIOD]:
        raise AssertionError("missing 28-tick return")
    if {frame[:2] for frame in trace} != {(0, 0), (0, 1), (1, 0), (1, 1)}:
        raise AssertionError("missing command")
    raw, changes = signature(trace, PERIOD)
    for data, flag in ((raw, False), (changes, True)):
        if any(data == data[d:]+data[:d] for d in range(1, PERIOD)):
            raise AssertionError("shorter period")
        got = decode(data, flag)
        if got != (expected, gap):
            raise AssertionError(("wrong recovered control", got, expected, gap))
    return raw


def replay(n=64, date=100000, backend="auto"):
    if n < 51 or date < 100000:
        raise ValueError("use n >= 51 and a replay date >= 100000")
    far = 980*n+FAR
    x, y = entries([0], [n]), entries([], [n])
    if [j for j, (u, v) in enumerate(zip(x.data, y.data)) if u != v] != [0]:
        raise AssertionError("wrong pair of inputs")
    engine, a, (first,) = histories(x, [NEAR], date, backend)
    _, b, (idle, second) = histories(y, [NEAR, far], date, backend)
    if a != (57, NEAR) or b != (980*n+237, far):
        raise AssertionError(("wrong first difference", a, b))
    if idle[7:] != idle[:-7]:
        raise AssertionError("idle prefix changed")
    raw = examine(first, 1, NEAR-57)
    other = examine(second, 0, FAR-237)
    fixed = split(first, idle, PERIOD)
    for shift in range(PERIOD):
        times = split(first[:2*PERIOD+2], second[shift:shift+2*PERIOD+2], PERIOD)
        if not shift:
            aligned = times
    return engine, raw, other, date+fixed[0], date+aligned[0]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, default=64)
    parser.add_argument("--date", type=int, default=100000)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, raw, other, fixed, both = replay(args.n, args.date, args.backend)
    print(f"{engine}  sampled from {args.date}")
    for target, word in ((NEAR+8, raw), (980*args.n+FAR+8, other)):
        bit, distance = decode(word)
        print(f"target {target}  {word}  answer {bit}  tap distance {distance}")
    print(f"first sampled split at the same target {fixed}, at respective targets {both}")


if __name__ == "__main__":
    main()
