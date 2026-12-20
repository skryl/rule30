"""Capture the period-29 odometer at the first physical trit departure."""

from argparse import ArgumentParser
from functools import cache
from typing import NamedTuple

from research.general.lamp_stop import carrier29_counter as counter
from research.general.lamp_stop.carrier29 import CLOCK
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def slots(i, n):
    """Total slot count. No data value is inspected."""
    if i < 0 or n < 0:
        raise ValueError("negative index")
    r = (n+9)//29
    for j in range(i):
        if (40+61*r) % (2 << j):
            r += 1 << j
    return 19+29*r


def _state(k, width):
    """One unary seed under the clock alone. Used for tap selection and decoding."""
    x = 1
    mask = (1 << width)-1
    for t in range(29*k):
        trit = int(CLOCK[(t+1) % 29])
        x = (x ^ ((x << 1) | (x << 2) | ((1 << trit)-1))) & mask
    return x


@cache
def tap(i):
    if i < 0:
        raise ValueError("negative level")
    k = 1 << i
    # A growing precision avoids simulating the entire 58*k cell bound.
    width = 16
    while not (d := _state(k, width) ^ 1):
        width *= 2
    return (d & -d).bit_length()-1


def decode(raw):
    """External low-to-high decoder. raw[0] denotes the least significant tap."""
    m = 0
    for j, bit in enumerate(raw):
        t = tap(j)
        if (_state(m, t+1) >> t) != int(bit):
            m += 1 << j
    return m


def board(bits, i, payload, *, fire=True):
    """At a fixed length every operand has its own unshared 715-site field."""
    bits = binary(bits)
    if payload not in (0, 1):
        raise ValueError("the payload must be binary")
    x = counter.board(bits.ljust(slots(i, len(bits)), "0"), fire)
    j = tap(i)
    field = "10011".ljust(j+1, "0")[:j+1] + str(int(payload))
    return Row(field[::-1]+x.data, x.start-len(field), x.left, x.right)


class Reading(NamedTuple):
    engine: str
    arrival: int
    marker: str
    taps: str
    decoded: int
    gate: str
    after: int
    edge: int


def observe(bits, i, payload, *, index=None, invert=False, backend="auto"):
    """Sample one unmodified run or a counterfactual run with a single flip."""
    if index is not None and invert:
        raise ValueError("choose just one causal edit")
    x = board(bits, i, payload)
    width = slots(i, len(bits))
    n = counter.port(width)
    target = -n-tap(i)-1
    edit = counter.event(bits, index) if index is not None else None
    # These are ALL possible first active ticks for a word of this length.
    # Collect one window at each, then locate the actual pulse from raw Rule 30.
    start = 6+488*width
    ticks = [start+29*r for r in range(len(bits)+1)]
    windows = []
    for t in ticks:
        windows.extend(((t, target+t, tap(i)+4), (t+1, target+t+1, 1)))
        windows.extend((t+r, 1-n+t+r, 2) for r in range(1, 4))
    engine, data = sample(x, windows, backend, flip=edit)
    for k, t in enumerate(ticks):
        field, after, *rest = data[5*k:5*k+5]
        if field[-2] == "1":
            break
    else:
        raise ValueError("no arrival in the permitted range")
    marker = "".join("2" if w[0] == "1" else w[1] for w in [field[-2:], *rest])
    taps = "".join(field[tap(i)+1-tap(j)] for j in range(i+1))
    if invert:
        # Flip the generated top tap at the physical arrival. Sampling is pre-edit.
        _, (after,) = sample(x, [(t+1, target+t+1, 1)], backend,
                             flip=(t, target+t+1))
    return Reading(engine, t, marker, taps, decode(taps), field[:3],
                   int(after), int(after) ^ int(field[0]))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="input bits in execution order")
    parser.add_argument("level", type=int, help="zero-based highest tap")
    parser.add_argument("--payload", type=int, default=0)
    parser.add_argument("--raise-at", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    a = (args.bits, args.level, args.payload)
    print("ordinary", observe(*a, backend=args.backend))
    print("flip tap", observe(*a, invert=True, backend=args.backend))
    if args.raise_at is not None:
        print("raise input", observe(*a, index=args.raise_at, backend=args.backend))


if __name__ == "__main__":
    main()
