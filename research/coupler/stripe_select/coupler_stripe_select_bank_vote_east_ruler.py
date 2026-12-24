"""Read the recurring sparse counter and first-mismatch selector on a single Rule 30 input."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east import encode
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_east_cadence import (
    EXAMPLE, PERIOD, Scan, observe,
)
from research.general.orbits.orbits import suffix


@dataclass(frozen=True)
class Turn:
    sender: Scan
    receiver: Scan
    word: str
    flags: str
    level: int


def rank(number):
    if number <= 0:
        raise ValueError("positive round number required")
    return (number & -number).bit_length()-1


def positions(base, spacing, count, backend, width=96):
    ticks = [spacing*(2 << i) for i in range(count)]
    windows = [(t, t-width, width) for t in ticks]
    _, frames = suffix(base, windows, backend)
    levels = tuple(row[::-1].index("1")+1 for row in frames)
    if any(a >= b for a, b in zip(levels, levels[1:])):
        raise AssertionError("non-increasing marker depths")
    return levels


def signals(sender, markers):
    bits, waits = [], []
    for marker in markers:
        answer, immediate = sender.block(marker, 1)
        bits.append(answer)
        waits.append(str(int(immediate[0])))
    return "".join(bits), "".join(waits)


def code(words, n):
    if any(len(w) != n for w in words):
        raise AssertionError("wrong width")
    for i in range(n):
        d = 1 << i
        for a, b in zip(words, words[d:]):
            if a[:i] != b[:i] or a[i] == b[i]:
                raise AssertionError("half-period law")
    period = 1 << n
    if len(set(words[:period])) != period or words[period:] != words[:-period]:
        raise AssertionError("counter coverage")
    return "".join(str(1-int(words[(1 << i)-1][i])) for i in range(n))


def first(word, ref):
    return next((i for i in range(len(ref)) if word[i] != ref[i]), len(ref))


def verify(turns, levels, n):
    answer = code([t.word for t in turns], n)
    timing = code([t.flags for t in turns], n)
    for i, t in enumerate(turns):
        a, b, k = t.sender, t.receiver, t.level
        if (a.marker != turns[0].sender.marker or b.marker != levels[k]
                or a.dates[-1] >= b.time):
            raise AssertionError("incorrect address or late source")
        if first(t.word, answer) != min(k, n) or first(t.flags, timing) != min(k, n):
            raise AssertionError("first disagreement")
        for j in range(n):
            if j <= k:
                raw = int(b.frame[levels[j]-1])
                if (raw != int(t.word[j] != answer[j]) or raw != int(t.flags[j] != timing[j])):
                    raise AssertionError("wrong polarity")
            if i+(1 << j) < len(turns):
                other = turns[i+(1 << j)].sender
                z = levels[j]-a.depth
                if a.answers[:z] != other.answers[:z] or a.answers[z] == other.answers[z]:
                    raise AssertionError("wrong first changed answer")
                if any(u-a.time != v-other.time for u, v in zip(a.dates[:z+2], other.dates)):
                    raise AssertionError("relative dates changed")
    return answer, timing


def replay(n=5, spacing=PERIOD, backend="auto"):
    if n < 1 or spacing <= 0 or spacing % (2*PERIOD) != PERIOD:
        raise ValueError("use positive width and an odd multiple of the example period")
    base = encode(EXAMPLE)
    levels = positions(base, spacing, n+2, backend)
    times = [spacing*i for i in range(1, (4 << n)+1)]
    engine, scans = observe(base, base.data, times, levels[n]+5, backend, width=96)
    turns = [Turn(a, b, *signals(a, levels[:n]), rank(m+1))
             for m, (a, b) in enumerate(zip(scans[::2], scans[1::2]))]
    refs = verify(turns, levels, n)
    return engine, levels, turns, refs


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=5)
    parser.add_argument("--spacing", type=int, default=PERIOD)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, levels, turns, refs = replay(args.width, args.spacing, args.backend)
    print(engine, len(turns), "rounds through", turns[-1].receiver.time)
    print("source", turns[0].sender.depth, "markers", levels, "references", refs)
    print("words", len(set(t.word for t in turns)), "flags", len(set(t.flags for t in turns)))
    for i, t in enumerate(turns[:8]):
        print(i, t.word, t.flags, t.receiver.marker, t.receiver.depth)


if __name__ == "__main__":
    main()
