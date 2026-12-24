"""Finite phase loadings on a common growing bank. No channel interventions."""
from itertools import combinations

from research.coupler.stripe_bank.coupler_stripe_bank_degree import (
    Row, TAPS, bank, sample,
)


def rows(width=2, backend="auto"):
    """Take literal moving slices of the same seed, padding to a common length."""
    if width not in (1, 2):
        raise ValueError("the short replay prepares one or two input bits")
    tap = TAPS[width-1]
    start = tap*(4 << (width-1))+4
    length = 2*(start+(4 << width))
    seed = Row("", 1, left=bank.WEST)
    samples = [(s, 1-s, length) for s in range(start, start+(4 << width), 4)]
    engine, data = sample(seed, samples, backend)
    loaded = {}
    for (s, _, _), word in zip(samples, data):
        if "1" in word[2*s:]:
            raise AssertionError("east boundary")
        row = Row(word, 1, left=bank.WEST)
        bits = tuple(row[j] for j in TAPS[:width])
        if bits in loaded:
            raise AssertionError("repeated input")
        loaded[bits] = s, row
    return engine, loaded


def trace(x, tap, t, length, backend="auto"):
    windows = [(u, tap+6-u, 4) for u in range(t, t+length+2)]
    name, cells = sample(x, windows, backend)
    reads = [tuple(map(int, w)) for w in cells]
    for i, (a, b, target, memory) in enumerate(reads[:-1]):
        if reads[i+1][2:] != (a ^ (b | target), b ^ (target | memory)):
            raise AssertionError(("update", t+i))
    return name, reads


def compare(records, period):
    """Require a split at a common site in every full tested period."""
    out = {}
    for a, b in combinations(sorted(records), 2):
        left, right = records[a], records[b]
        events = []
        for i in range(len(left)-2):
            if left[i][2] != right[i][2] or left[i+1][2] == right[i+1][2]:
                continue
            if left[i][:2] == right[i][:2]:
                raise AssertionError("identical operands")
            # The memory update takes the control from the just-written target.
            modes = []
            for seq in (left, right):
                _, pin, target, _ = seq[i+1]
                modes.append(tuple(pin ^ (target | v) for v in (0, 1)))
            if (modes[0][0] == modes[0][1]) == (modes[1][0] == modes[1][1]):
                raise AssertionError("wrong memory response")
            events.append(i)
        if not events or any(not any(t <= i < t+period for i in events)
                             for t in range(len(left)-period-1)):
            raise AssertionError(("missing split", a, b))
        out[a, b] = events[0]
    return out


def experiment(width=2, rank=2, backend="auto"):
    if not 1 <= width <= rank+1 <= 3:
        raise ValueError("choose an available rank at or above every input")
    _, cases = rows(width, backend)
    date = (512, 1536, 434000)[rank]
    period = 8 << rank
    records = {}
    for bits, (_, row) in cases.items():
        name, records[bits] = trace(row, TAPS[rank], date, 2*period, backend)
    out = compare(records, period)
    return name, {k: date+v for k, v in out.items()}


if __name__ == "__main__":
    engine, words = rows()
    print(engine, "slices", [(bits, t) for bits, (t, _) in sorted(words.items())])
    for rank in (1, 2):
        print(TAPS[rank], experiment(rank=rank))
