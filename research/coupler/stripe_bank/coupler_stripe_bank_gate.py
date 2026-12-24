"""Replay a three-pin Rule 30 gate and check both entire positive prefixes."""
from itertools import product

from research.coupler.stripe_bank.coupler_stripe_bank_window import initial as parent
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

DATE = 310_000
TARGET = 214_124
INPUTS = tuple(product((0, 1), repeat=3))


def initial(q, r, s):
    if (q, r, s) not in INPUTS:
        raise ValueError("expected three bits")
    row = parent(q, r, pins=True)
    return Row(row.data + "00" + str(s), 1, left=row.left)


def inspect(q, r, s, backend="auto"):
    row = initial(q, r, s)
    windows = [(45, 1-45, 118)]
    windows.extend((t, 1-t, TARGET) for t in (DATE, DATE+16, DATE+32))
    engine, (early, before, after, back) = sample(row, windows, backend)
    if early[-1] != str(q & (1-r)):
        raise AssertionError("near decision")
    if before != back or before[:-1] != after[:-1]:
        raise AssertionError("period or half period")
    observed = before[29]+before[117]+before[-1]+after[-1]
    expected = f"{q}{(1-q) | r}{1-(r & (q ^ s))}{r & (q ^ s)}"
    if observed != expected:
        raise AssertionError(((q, r, s), observed, expected))
    return engine, early, before, after


def compare(views):
    for q, r in product((0, 1), repeat=2):
        left, right = (views[q, r, s] for s in (0, 1))
        for a, b in zip(left[2:], right[2:], strict=True):
            if a[:-1] != b[:-1] or (a[-1] != b[-1]) != bool(r):
                raise AssertionError(("S selected by R", q, r))
    for s in (0, 1):
        if views[0, 0, s][1] != views[0, 1, s][1]:
            raise AssertionError("erasure through 118")
    return "".join(views[key][-1][-1] for key in INPUTS)


def replay(backend="auto"):
    views = {key: inspect(*key, backend=backend) for key in INPUTS}
    return views[0, 0, 0][0], compare(views)


if __name__ == "__main__":
    print("Q R S in lexicographic order, last bit at tick", DATE+16, replay())
