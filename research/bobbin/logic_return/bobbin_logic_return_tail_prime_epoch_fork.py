"""A computed choice of address and a gate on an independent operand.

Short programs have literal pins C,A,B. The release experiment computes
C from a formula and computes f(A,C) with no assumption on eastern data
at contact. These are different input layouts.
"""
from argparse import ArgumentParser
from itertools import product

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_west as west
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, binary

STOCK = 0xCAE2D4F46
BEFORE = 0x2D4F46CAE
CONTROL = 0xC37C7F91C0DA0CFC
SLOTS = ((9, 121, 1706), (9, 115, 6185))
# On the first 30 ticks ray 65 reads a time word XOR C, low bit first.
# The command at rays 63,64 is the temporal difference and a zero.
DRIVES = (0x3E7C1164, 0x8E91AB4, 0x3C76D364, 0x2E809A74)


def literal(c, a, b, east=""):
    if any(v not in (0, 1) for v in (c, a, b)):
        raise ValueError("three input bits required")
    w = CONTROL | c << 65 | 7 << 66 | a << 77 | b << 70
    return Row(f"{w:0122b}"[::-1]+binary(east), 0, f"{STOCK:036b}")


def program(a, b, c, east=""):
    """Compile four phase tables directly from their temporal drives."""
    if any(v not in (0, 1) for v in (c, a, b)):
        raise ValueError("three input bits required")
    drive = DRIVES[a+2*b]
    row = [(STOCK >> (j % 36)) & 1 for j in range(-180, 0)]
    row += [(CONTROL >> i) & 1 for i in range(65)]
    for t in reversed(range(30)):
        backwards = [0, ((drive ^ (drive >> 1)) >> t) & 1]
        for v in reversed(row[2:]):
            backwards.append(v ^ (backwards[-1] | backwards[-2]))
        row = backwards[::-1]
    return Row("".join(map(str, row))+str(c)+binary(east), -180, f"{STOCK:036b}")


def observations(row, start, steps, backend):
    if steps < 1 or backend == "python" or not EXE.is_file():
        raise ValueError("use orbit_fast and positive step count")
    points = [(t, 65-t, 57) for t in range(start, start+6*steps, 3)]
    return sample(row, points, backend)


def check(raw, c, d):
    for i, r in enumerate(raw):
        bit = d ^ ((i // 2) & 1)
        if i % 2:
            expected = (1-c | bit, c | (1-bit))
        else:
            expected = (c & bit, bit)
            if int(r[0]) != c:
                raise AssertionError("selector changed")
        if (int(r[50]), int(r[56])) != expected:
            raise AssertionError((i, r, expected))


def addresses(row, c, backend="auto"):
    """Use the first unequal moving cell at delays 3, 6 and 12."""
    if backend == "python" or not EXE.is_file():
        raise ValueError("build orbit_fast for the physical replay")
    points = [(t, -t, 6186) for t in (16380, 16383, 16386, 16392)]
    engine, raw = sample(row, points, backend)
    places = tuple(next(i for i, (x, y) in enumerate(zip(raw[0], r)) if x != y) for r in raw[1:])
    if places != SLOTS[c]:
        raise AssertionError((c, places))
    return engine, places, int(raw[0][:places[2]][::-1], 2)


def verify(backend="auto"):
    for c, a, b in product(range(2), repeat=3):
        d = b if c else a
        x = literal(c, a, b)
        y = program(a, b, c, "01100"*35)
        for t, row in ((108, x), (138, y)):
            engine, raw = observations(row, t, 24, backend)
            check(raw, c, d)
            addresses(row, c, backend)
    return engine


def gate(formula, values, a, function, backend="auto", *, steps=8, full=False):
    """Truth-table bit a+2*c is the output on independent A and computed C."""
    if function not in range(16) or a not in (0, 1):
        raise ValueError("expected a four-bit function and one operand")
    z = west.source(formula, values)
    goal = program((function >> a) & 1, (function >> (a+2)) & 1, 0)
    phase = f"{BEFORE:036b}"[::-1]
    width = 65+34*z.tick+36*6 if full else 1+2*(138+6*steps)
    engine, row = z.place(goal, 65, width, phase[0]+phase[:0:-1] if full else "0", backend)
    read, raw = observations(row, z.tick+138, steps, backend)
    c = west.reference(formula, values)
    d = (function >> (a+2*c)) & 1
    check(raw, c, d)
    if engine != read:
        raise AssertionError("backend mismatch")
    return engine, z.tick+138, c, d, SLOTS[c]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--gate", type=lambda x: int(x, 16))
    parser.add_argument("--backend", default="auto", choices=("auto", "avx2", "avx512"))
    parser.add_argument("--full", action="store_true")
    parser.add_argument("--targets", action="store_true")
    args = parser.parse_args()
    if args.gate is None:
        print(verify(args.backend), SLOTS)
        if args.targets:
            for c, d in product(range(2), repeat=2):
                _, _, w = addresses(literal(c, d, d), c, args.backend)
                print(c, d, hex(w))
    else:
        for a, c in product(range(2), repeat=2):
            print(a, gate("x", {"x": c}, a, args.gate, args.backend, full=args.full))


if __name__ == "__main__":
    main()
