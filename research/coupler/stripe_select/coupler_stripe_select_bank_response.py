"""Two pin settings, generated receivers and the first return with the emitted bit."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.coupler.stripe_select.coupler_stripe_select_bank import (
    PROGRAM, TAPS, Put, bank, field, seed,
)
from research.coupler.stripe_select.coupler_stripe_select_bank_dispatch import predict, stream
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def inputs(compiled):
    """The sending tap at ray 30. The initial rows differ only in the one pin."""
    if not compiled:
        j, _, bits = bank.schedule(0, (), 128)
        prefix = "".join(str(bits >> i & 1) for i in range(j-1))
        return tuple(Row(prefix+str(b)+"1100", 1, left=bank.WEST) for b in (0, 1)), 0
    load = field(PROGRAM+(Put(1, 0, 0),), ())[1]
    elapsed = 31+(3-(load+31) % 4)
    date, correction = predict(stream(load, ()), elapsed)
    ops = PROGRAM+(Put(1, 0, correction),)
    return tuple(seed(ops, (), b) for b in (0, 1)), load+date


def fires(frames, t):
    """Raw 01 marker, two copies, high guard and first use of the command."""
    if frames[t+1][-3:-1] != "01":
        return False
    bit = frames[t][-6]
    if frames[t+2][-3:] != bit+bit+"1" or frames[t+3][-1] == bit:
        raise AssertionError(("bad emission", t))
    return True


def first(frames, t, p):
    for d in range(1, p+1):
        if fires(frames, t+d):
            bit = int(frames[t+d][-6])
            return d, bit ^ int(frames[t][-6])
    raise AssertionError(("no event", t))


def changes(frames, p):
    answers = tuple(first(frames, t, p)[1] for t in range(p+1))
    if answers[p] != answers[0] or len(set(answers)) != 2:
        raise AssertionError("bad response period")
    for t, (a, b) in enumerate(zip(answers, answers[1:])):
        mode = fires(frames, t+1)
        if (a ^ (not mode and b)) != int(frames[t][-8]):
            raise AssertionError(("pulse reconstruction", t))
        if (not mode and a == b) != fires(frames, t+2):
            raise AssertionError(("mode reconstruction", t))
    return answers[:-1]


def check(frames, t, p):
    """Search all earlier dates, comparing the entire lower field at each."""
    d, a = first(frames, t, p)
    gap = p if a else 2*p
    for r in (0, 1):
        u = t if int(frames[t][-6]) == r else t+p
        for _ in range(3):
            if int(frames[u][-6]) != r or first(frames, u, p) != (d, a):
                raise AssertionError(("wrong reuse", u))
            old = frames[u][:-6]
            if old != frames[u+p][:-6] or int(frames[u+p][-6]) == r:
                raise AssertionError(("wrong half-period", u))
            r ^= a
            target = old+str(r)
            for i in range(1, 2*p+1):
                if frames[u+i][:-5] == target:
                    if i != gap:
                        raise AssertionError(("premature restoration", u, i))
                    break
            else:
                raise AssertionError(("missed restoration", u))
            u += gap
    return d, gap


@dataclass(frozen=True)
class Report:
    engine: str
    source: int
    receiver: int
    date: int
    changes: tuple
    waits: tuple
    returns: tuple


def replay(compiled=False, rank=1, backend="auto"):
    if rank not in (1, 2):
        raise ValueError("the short replay covers generated ranks 1 and 2")
    j, p = TAPS[rank], 4 << rank
    start = (8192 if compiled else 1024) if rank == 1 else 500000
    rows, launch = inputs(compiled)
    x, y = rows
    if (x.start, x.left, x.right) != (y.start, y.left, y.right) or sum(
            a != b for a, b in zip(x.data, y.data, strict=True)) != 1:
        raise AssertionError("not a one-pin experiment")
    lower = x.start-len(x.left)
    windows = [(t, TAPS[0]-t, 6) for k in range(7 if compiled else 1)
               for t in range(launch+p*k, launch+p*k+4)]
    cut = len(windows)
    windows.extend((t, lower-t, j+6-lower) for t in range(start, start+9*p+5))
    traces = []
    for pin, row in enumerate(rows):
        engine, samples = sample(row, windows, backend)
        for t in range(0, cut, 4):
            if not fires(samples, t) or int(samples[t][-6]) != pin:
                raise AssertionError(("bad source", pin, t))
        traces.append(samples[cut:])
    words = tuple(changes(f, p) for f in traces)
    t = next(i for i in range(p) if words[0][i] != words[1][i])
    waits, returns = zip(*(check(f, t, p) for f in traces), strict=True)
    if set(returns) != {p, 2*p}:
        raise AssertionError("missing conditional renewal")
    return Report(engine, launch, j, start+t, words, waits, returns)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--compiled", action="store_true")
    parser.add_argument("--deep", action="store_true")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.compiled, 2 if args.deep else 1, args.backend))


if __name__ == "__main__":
    main()
