"""Native checks of short synchronized scripts and arbitrarily remote reads.

The short programs are finite Z3 witnesses, independent of the large
general compiler in TransitSpoolTable. The long read starts at one
command boundary and checks the delivery and multiplexer directly.
"""
from argparse import ArgumentParser
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


# Low bit at ray zero. Command bit i applies in the i-th eight-tick gap.
PROGRAMS = (
    0x0000000000000000, 0x01C4B6D1A0E62388, 0x838303DCE0000005, 0x83E803D9CF98088D,
    0xD7E4909C9F0FCDF5, 0xD6F9481D85277F93, 0xD6F9401D8D24FE1A, 0xF33FB3FF70839F93,
    0x1B8E388888888888, 0x1B7C2C22175DBF07, 0x1B5FE92492489005, 0xD07064E01DBC17BB,
    0xC70F8240BFFE248D, 0xDAB62F94B00FB311, 0xDB06761803FFFFE3, 0xD90988888888888D,
)


def check_bit(*values):
    if any(x not in (0, 1) for x in values):
        raise ValueError("bits required")


def seed(script, a, b, scratch):
    check_bit(a, b, scratch)
    if len(binary(script)) != 4:
        raise ValueError("the compact example uses four commands")
    program = PROGRAMS[int(script[::-1], 2)] | (1 << 128)
    return Row(f"{scratch}{b}{a}" + f"{program:0129b}"[::-1], -3)


def replay(script, a, b, scratch=0, *, backend="auto", edit=None):
    """Return the raw (A,B,scratch) readings at all five visible boundaries."""
    row = seed(script, a, b, scratch)
    if edit is not None and edit not in range(4):
        raise ValueError("only command boundaries 0 through 3 precede a write")
    flip = None if edit is None else (8*edit, 8*edit-2)
    name, samples = sample(row, [(t, t-3, 132) for t in range(33)], backend, flip=flip)
    gates = []
    for t, cells in enumerate(samples):
        # The remote one stays clear of data and gives every tick a distinct marker.
        assert cells[67:].index("1") == 64-2*t
        if t % 8:
            continue
        s, y, x = map(int, cells[:3])
        assert (x, y, s) == (a, b, scratch)
        gates.append((x, y, s))
        i = t//8
        if i < 4:
            b ^= (a & int(script[i])) ^ int(i == edit)
    return name, gates


def remote(level, b, p, q, *, tail="", backend="auto", edit=False):
    """Use a gap of 512*level rays. The eastern continuation is arbitrary."""
    check_bit(b, p, q)
    if level < 1:
        raise ValueError("choose a positive level")
    d = 256*level
    j = -10-2*d
    record = f"1{p}10{q}001"
    x = Row(record + "0"*(2*d) + f"{b}1" + binary(tail), j)
    flip = (d, j+d+8) if edit else None
    name, (arrival, result) = sample(x, [(d, j+d, 10), (d+5, j+d+5, 1)], backend, flip=flip)
    assert arrival == record + f"{b}1"
    assert int(result) == (q if b ^ int(edit) else p)
    return name, arrival, result


def all_cases(backend):
    for i in range(16):
        for a, b, z in product(range(2), repeat=3):
            name, _ = replay(f"{i:04b}", a, b, z, backend=backend)
    print(name, "128 program/input combinations")
    for level in (1, 2, 8):
        for b, p, q, edit in product(range(2), repeat=4):
            name, _, _ = remote(level, b, p, q, edit=edit, backend=backend, tail="011001")
    print(name, "24 remote reads and 24 separate diagnostics")


if __name__ == "__main__":
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--script", default="1101")
    arg.add_argument("--bits", default="101", help="A, B and the scratch input")
    arg.add_argument("--level", type=int, default=1)
    arg.add_argument("--backend", choices=("auto", "python", "scalar", "avx2", "avx512"), default="auto")
    arg.add_argument("--all", action="store_true")
    args = arg.parse_args()
    if args.all:
        all_cases(args.backend)
    else:
        a, b, c = map(int, binary(args.bits))
        name, data = replay(args.script, a, b, c, backend=args.backend)
        print(name, "A B scratch")
        for i, (x, y, s) in enumerate(data):
            print(8*i, x, y, s)
        print("Separate remote read at delay", 256*args.level)
        print(remote(args.level, b, 0, 1, backend=args.backend))
