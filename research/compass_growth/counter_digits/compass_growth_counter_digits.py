"""Moving raw digits and a one-cell release on the joint Rule 30 machine.

A digit is the rightmost discrepancy at a dyadic delay. At its crossing
the same edit both complements that digit and sends a wave to 0011.
"""

import argparse
from dataclasses import dataclass

from research.compass_growth.counter_line.compass_growth_counter_line import encode
from research.compass_growth.counter_rates.compass_growth_counter_rates import pack, script, unpack
from research.compass_growth.counter_stop.compass_growth_counter_stop import PATTERN
from research.general.orbits.orbits import sample
from research.two_ray.overview.two_ray import advance


SLOTS = ((0, 9), (0, 10), (0, 11), (1, 11), (2, 11), (3, 11),
         (3, 12), (4, 12), (5, 12), (6, 12), (6, 13))


def geometry(word):
    x, y, b = unpack(word)
    if not ((b+y+x.bit_count()) & 1):
        raise ValueError("a halted input has no growth register")
    program = script(x, y)
    length = len(program)
    return encode(program, b), length+10, 8+104*length, 23+106*length


def taps(word, count, stride=1):
    """Precisely locate the first count digits by finite suffix evolution.

    The first disagreement is identical at every odd multiple of a delay.
    A missing difference requests a wider suffix, never a different row.
    """
    if count < 0 or stride <= 0 or not stride & 1:
        raise ValueError("expected nonnegative count and positive odd stride")
    seed, start, _, top = geometry(word)
    width = max(64, 3*count)
    while True:
        bits = sample(seed, [(start, top+1-width, width)], "python")[1][0]
        z = q = int(bits, 2)
        mask = (1 << width)-1
        result = []
        for i in range(count):
            q = advance(q, stride << max(0, i-1), mask)
            diff = q ^ z
            if not diff:
                break
            result.append(top-((diff & -diff).bit_length()-1))
        if len(result) == count:
            return tuple(result)
        width *= 2


@dataclass(frozen=True)
class Trial:
    backend: str
    ray: int
    gap: int
    tick: int
    site: int
    stage: int
    first: int


def replay(word, k=None, backend="auto", *, gap=None):
    """Check the unedited orbit, then one toggle and its exact first alarm."""
    seed, start, edge, top = geometry(word)
    if (k is None) == (gap is None) or (k is not None and k < 0):
        raise ValueError("choose a nonnegative digit or a ray gap")
    if k is not None:
        gap = edge-taps(word, k+1)[k]
    if gap < 13:
        raise ValueError("the crossing requires a gap of at least 13")
    j = edge-gap
    stage, offset = SLOTS[gap % 11]
    tick = start+gap-offset
    site = edge-offset
    center = edge-12-stage//2
    flight = 26*(8*(start-10)-1)+18-stage
    through = tick+flight
    receiver = [(t, -2, 4) for t in range(through+1)]
    prefix = (tick, center, 5)
    track = [(tick+t, site+t, top-j+1) for t in (1, 2, 11, 143, flight)]
    windows = sorted(set(receiver+[prefix]+track))

    def read(flip):
        name, raw = sample(seed, windows, backend, flip=flip)
        seen = dict(zip(windows, raw))
        first = next((q[0] for q in receiver if seen[q] == "0011"), None)
        return name, seen, first

    _, before, silent = read(None)
    name, after, first = read((tick, site))
    if silent is not None or first != through:
        raise AssertionError(("detector", silent, first, through))
    phase = 47+39*stage-stage//2
    expected = "".join(str(PATTERN >> ((phase+p) % 143) & 1) for p in range(5))
    if before[prefix] != expected or after[prefix] != expected:
        raise AssertionError(("phase", prefix, expected, before[prefix]))
    for key in track:
        a, b = before[key], after[key]
        if a[0] == b[0] or a[1:] != b[1:]:
            raise AssertionError(("digit", key, a, b))
    return Trial(name, j, gap, tick, site, stage, first)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--bit", type=int, default=1, choices=(0, 1))
    choose = parser.add_mutually_exclusive_group(required=True)
    choose.add_argument("--digit", type=int)
    choose.add_argument("--gap", type=int)
    parser.add_argument("--backend", default="auto",
                        choices=("auto", "python", "scalar", "avx2", "avx512"))
    args = parser.parse_args()
    print(replay(pack(args.x, args.y, args.bit), args.digit, args.backend, gap=args.gap))
