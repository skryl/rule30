"""A count of data-dependent decisions addresses a literal Rule 30 table."""

from argparse import ArgumentParser
from itertools import product

from research.general.orbits import orbits
from research.quick_library.pace.quick_library_pace import PULSE, MARKER, bits, crossing, strip, view
from research.quick_library.pulse.quick_library_pulse import evolve
from research.general.rule30.rule30 import Row, binary


ZERO = 0x949652D94B6594B652D94B65
LOSS = 0xF03E1C000F03E1C000


def cell(b):
    if b not in (0, 1):
        raise ValueError("expected one bit")
    return ZERO | (b << 85)


def validate():
    """Exhaust both cells, every continuation and every quiet alignment."""
    sizes = []
    for b in range(2):
        sizes.append(crossing(cell(b), 96, PULSE, PULSE, 72, LOSS))
        lo = view(cell(b), 96, 11)
        for high in range(16):
            z = lo | (PULSE << 96) | (high << 106)
            assert (evolve(z, 1) >> 85) & 1 == b
            assert (evolve(z, 13) >> 82) & 3 == 1+b
        assert (cell(b) >> 82) & 3 == 1
    for b, c, phase in product(range(2), range(2), range(12)):
        z = view(cell(b), 96, phase) | (view(cell(c), 96, phase) << 96)
        assert all((z >> i) & 1023 != PULSE for i in range(96))
    return sizes


def row(address, pairs, table):
    """The first digit is table entry zero, the westernmost literal."""
    if len(binary(table)) != len(pairs)+1:
        raise ValueError("use one more table bit than the number of records")
    count = 20*len(pairs) + 6
    blank = bits(ZERO, 96)
    data = "".join(bits(cell(int(b)), 96) for b in table)
    data += blank * (count-len(table)) + strip(address, pairs, 2)
    return Row(data, 25-96*count, blank[::-1], "0")


def replay(address, pairs, table, *, extra=0, backend="auto"):
    """Find first contact, read the stationary answer and follow the outgoing pulse.

    Sampling is independent of the logical score. The final time is a
    numerical test bound valid for this finite family.
    """
    if extra < 0:
        raise ValueError("negative number of additional reads")
    seed = row(address, pairs, table)
    bound = 455 + 1920*len(pairs)
    windows = [(t, -10, 20) for t in range(bound+14)]
    engine, trace = orbits.sample(seed, windows, backend)
    hit = next(t for t, text in enumerate(trace) if text[10:] == MARKER)
    result = trace[hit+1][0]
    assert trace[hit+13][9:11] == ("01" if result == "1" else "10")
    if extra:
        behind = []
        for k in range(1, extra+1):
            t, j = hit+72*k, -24*k
            behind.extend(((t, j, 10), (t+1, j-10, 1), (t+13, j-1, 2)))
        _, trail = orbits.sample(seed, behind, backend)
        for marker, raw, pair in zip(trail[::3], trail[1::3], trail[2::3]):
            assert marker == MARKER
            assert pair == ("01" if raw == "1" else "10")
            result += raw
    return engine, hit, result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("address", type=int, choices=(0, 1))
    parser.add_argument("table")
    parser.add_argument("pairs", nargs="*", metavar="PAIR")
    parser.add_argument("--extra", type=int, default=0)
    args = parser.parse_args()
    engine, tick, data = replay(args.address, args.pairs, args.table, extra=args.extra)
    print(f"{engine}, first contact at tick {tick}, site 0 at tick {tick+13} holds {data[0]}")
    if args.extra:
        print(f"following moving outputs {data[1:]}")
