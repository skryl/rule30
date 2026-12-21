"""Independent literal instructions downstream of active count tests.

The small demonstration uses the aligned 456-tick sensor and one debit
or reload per slot. The long ten- and thirty-state scans use the same
spacer with larger sensors and arithmetic blocks.
"""
from argparse import ArgumentParser
from functools import lru_cache
from itertools import product

from research.bobbin.relay import bobbin_relay_rail_twenty_three_logic_flow as flow
from research.bobbin.relay import bobbin_relay_rail_twenty_three_logic_flow_aligned as aligned
from research.general.complexity.three import Segments
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def age(slots, periods, ops):
    """Elapsed ticks divided by 12. The first two ticks prepare the raw pins."""
    if slots < 0 or periods < 0 or ops < 0:
        raise ValueError("negative size")
    return (10*periods + 303*ops) * ((10**slots-1)//9)


def layout(slots):
    """Yield (entry period, arithmetic period, arithmetic ray, literal ray)."""
    n = 16
    for t in range(slots):
        j = age(t, 38, 1)
        k = j + 38
        n += aligned.SPAN + 168*k
        yield j, 10*k, n, n+985
        n += flow.WIDTH


@lru_cache(maxsize=4)
def plate(j, backend="auto"):
    """Independent of every data bit, including those of previous slots."""
    raw = aligned.selector() + flow.TILES[0]*(12*(j+38))
    if not j:
        return raw
    # Undo earlier periods on this region only. All that reaches the
    # next instruction is a whole number of undisturbed clock periods.
    builder = Segments()
    builder.parts.extend((("", aligned.Q[::-1]*j), (raw[::-1], "")))
    return builder.build(backend)[::-1]


def seed(bits, backend="auto"):
    if len(bits) > 3 or any(b not in (0, 1) for b in bits):
        raise ValueError("this replay accepts at most three binary inputs")
    chunks = [aligned.entrance(0)]
    for (j, _, _, _), b in zip(layout(len(bits)), bits, strict=True):
        chunks.extend((plate(j, backend), flow.instruction("0012", "0000", b)))
    chunks.append(flow.TILES[0][:11])
    word = aligned._advance("".join(chunks), 2)
    return Row(word[::-1], 1-len(word))


def read(row, slots, backend="auto"):
    """Read diagnostic markers and one raw zero bit on the same orbit."""
    marks = []
    n = 16
    for _, k, n, _ in layout(slots):
        marks.append(list(aligned.pair_samples(12*k-2, n, bound=1)))
        n += flow.WIDTH
    if n+11 != len(row.data):
        raise ValueError("unexpected board size")
    t = 12*age(slots, 38, 1) + 13
    windows = [w for pair in marks for w in pair] + [(t, t-n-10, 1)]
    engine, values = sample(row, windows, backend)
    states = [aligned.decode(values[2*i:2*i+2]) for i in range(slots)]
    return engine, states, int(values[-1])


def audit(slots=2, backend="auto"):
    zero = seed([0]*slots, backend)
    pins = [-n for _, _, _, n in layout(slots)]
    print("Cells", len(zero.data), "pins", pins)
    t = 12*age(slots, 38, 1) + 13
    print("Read at tick", t, "site", t+zero.start)
    for inputs in product((0, 1), repeat=slots):
        row = seed(inputs, backend)
        mask = sum(b << -site for b, site in zip(inputs, pins, strict=True))
        if int(row.data, 2) != int(zero.data, 2) | mask or int(zero.data, 2) & mask:
            raise AssertionError("input wiring changed")
        engine, states, answer = read(row, slots, backend)
        x = 0
        expected = []
        for bit in inputs:
            expected.append((x, int(x == 0)))
            x = 0 if x else bit
        if states != expected or answer != int(x == 0):
            raise AssertionError((inputs, states, answer, expected, x))
        print(engine, inputs, states, answer)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--slots", type=int, default=2, choices=range(4))
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    audit(args.slots, args.backend)
