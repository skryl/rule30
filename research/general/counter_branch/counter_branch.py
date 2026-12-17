"""Literal Rule 30 replay and separate generation of the periodic proof witnesses."""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass
from itertools import product

WEST = 0x65716A7A3
PATCH = 0x21BE3FC8E06D067E


def initial(bits):
    if len(bits) != 2 or any(c not in "01" for c in bits):
        raise ValueError("expected two binary digits")
    return PATCH | (int(bits[0]) << 62) | (int(bits[1]) << 63)


def rows(bits, ticks, width=6200, *, flip=False, suffix=0):
    """Rays 0 to width−1 at each tick. The two westernmost source cells
    are discarded per update. There are no boundary inputs during a run.
    """
    if ticks < 0 or width < 65 or suffix < 0:
        raise ValueError("invalid extent or suffix")
    copies = (2*ticks+35)//36
    base = 36*copies
    mask = (1 << width)-1
    west = WEST*((1 << base)-1)//((1 << 36)-1)
    x = west | (((initial(bits) | (suffix << 65)) & mask) << base)
    for tick in range(ticks+1):
        if flip and tick == 2:
            x ^= 1 << (base+64)
        yield (x >> base) & mask
        # Extra bits past the right edge never reach the observed region.
        x = x ^ ((x >> 1) | (x >> 2))
        base -= 2


@dataclass(frozen=True)
class Digit:
    delay: int
    address: int
    settled: int


def survey(bits, steps=8400, **options):
    """Measure the first differing bit for each delay. Its initial match
    survives a whole delay before the measurement is accepted.
    """
    periods = (3, 6, 12)
    recent = deque(maxlen=max(periods))
    starts = {}
    gate = None
    for t, row in enumerate(rows(bits, steps, **options)):
        if t == 2:
            gate = (row >> 64) & 1
        for p in periods:
            if t < p:
                continue
            delta = row ^ recent[-p]
            j = (delta & -delta).bit_length()-1
            if p not in starts or j != starts[p].address:
                starts[p] = Digit(p, j, t-p)
        recent.append(row)
    if any(p not in starts or starts[p].address < 0 or
           starts[p].settled+2*p > steps for p in periods):
        raise ValueError("increase replay time or width")
    return gate, tuple(starts[p] for p in periods)


def bitword(traces):
    return sum((trace & 1) << i for i, trace in enumerate(traces))


def recover():
    """Recover the west and the 64-cell prefix by moving backward
    from two six-bit traces at rays 62 and 63. Bit zero is time zero.
    """
    a, b = 0x17, 0
    seen = {}
    traces = []
    while (a, b) not in seen:
        seen[a, b] = len(traces)
        traces.append(b)
        a, b = ((b >> 1) | ((b & 1) << 5)) ^ (a | b), a
    split = seen[a, b]
    return traces[split:][::-1], traces[:split][::-1]


def choices(a, b, period):
    """Periodic completions one ray to the east."""
    for low in (0, 1):
        w, bit = 0, low
        for t in range(period):
            w |= bit << t
            bit = ((a >> t) ^ ((b >> t) | bit)) & 1
        if bit == low:
            yield w


def extend(traces, mode):
    """Set the phase at the zero separator, then use forced nonzero
    transitions until the next separator. At most two extra periods
    are needed to generate all the references used here.
    """
    if not traces or traces[-1] or mode not in (0, 1):
        raise ValueError("expect a zero neighbor and one phase bit")
    a = traces[-2]
    period = 6
    if a.bit_count() % 2:
        traces = [w | (w << period) for w in traces]
        period *= 2
    traces = traces + [next(w for w in choices(traces[-2], 0, period) if w & 1 == mode)]
    while traces[-1]:
        w, = choices(*traces[-2:], period)
        traces.append(w)
        if len(traces) > 6200:
            raise ValueError("no separator in the reference range")
    return traces


def witnesses():
    _, start = recover()
    for mode in (0, 1):
        first = extend(start, mode)
        yield mode, None, first
        for phase in (0, 1):
            yield mode, phase, extend(first, phase)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--flip", action="store_true", help="reverse only the tick-two output")
    parser.add_argument("--witnesses", action="store_true", help="show the separate proof references")
    args = parser.parse_args()
    if args.witnesses:
        for mode, phase, path in witnesses():
            print("mode", mode, "phase", phase, "end", len(path), "reference", hex(bitword(path)))
        return
    print("Input   tick 2     p=3      p=6      p=12    first stable comparisons")
    for a, b in product("01", repeat=2):
        gate, digits = survey(a+b, flip=args.flip)
        print(f" {a}{b}        {gate:1d}  ", *(f"{d.address:7d}" for d in digits),
              "    ", *(d.settled for d in digits))


if __name__ == "__main__":
    main()
