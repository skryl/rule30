"""Independent checks of the local lemma and a single persistent source.

Two autonomous rows are used throughout, differing only at ray h at
time zero. The source is a short-period example from the rank tower.
"""

from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def step(x):
    return (x << 2) ^ ((x << 1) | x)


def local():
    """Exhaust the 5+5 input cells without using the Lean conclusions."""
    valid = 0
    for x, y in product(range(32), repeat=2):
        z, w = step(x), step(y)
        mask = x ^ y
        if not mask & 3 or (mask ^ z ^ w) & 28:
            continue
        if (mask ^ step(z) ^ step(w)) & 16:
            continue
        if (z ^ y) & 24 or (w ^ x) & 24:
            raise AssertionError((x, y, z, w))
        valid += 1
    return valid


def histories(h, period, start, width, ticks, backend="auto"):
    """Keep the whole lower prefix of a single fixed phase. Blank the east."""
    _, (prefix,) = sample(Row("11"), [(start, -start, h)], backend)
    windows = [(t, h-t-2, width+2) for t in range(ticks+1)]
    name, a = sample(Row(prefix+"0"), windows, backend)
    _, b = sample(Row(prefix+"1"), windows, backend)
    x = [int(row[::-1], 2) for row in a]
    y = [int(row[::-1], 2) for row in b]
    if period % 2 or period <= 0:
        raise ValueError("expected positive even complement time")
    for t, (v, w) in enumerate(zip(x, y)):
        if (v ^ w) & 7 != 4 or t >= period and (x[t-period] ^ v) & 4 != 4:
            raise AssertionError(("source", t))
    return name, x, y


def events(x, y):
    """Bit d records a common old bit and opposite next values at ray h+d."""
    for a, b, c, d in zip(x, y, x[1:], y[1:]):
        equal = ~(a ^ b)
        fresh = equal & (c ^ d)
        left = (a ^ b) << 2
        guard = ((a ^ b) << 1) & ~a
        if (fresh & (left ^ guard)) != fresh:
            raise AssertionError("effective control")
        yield fresh >> 2


def replay(h=8, period=2, start=64, width=260, ticks=2048, backend="auto"):
    """Check every complete sliding interval in every five-cell band."""
    if width < 5 or ticks < 6*(width-5+period+6):
        raise ValueError("need one full bound for each band")
    name, x, y = histories(h, period, start, width, ticks, backend)
    covered = [f | f >> 1 | f >> 2 | f >> 3 | f >> 4 for f in events(x, y)]
    maximum = 0
    for d in range(width-4):
        gap, bound = 0, 6*(d+period+6)
        for mask in covered:
            gap = 0 if mask >> d & 1 else gap+1
            if gap >= bound:
                raise AssertionError(("window", d, bound))
            maximum = max(maximum, gap)
    return name, maximum


if __name__ == "__main__":
    print("local", local(), flush=True)
    for pin, period, start in [(8, 2, 64), (29, 4, 256), (400, 8, 4096), (87867, 16, 200000)]:
        print(pin, replay(pin, period, start), flush=True)
