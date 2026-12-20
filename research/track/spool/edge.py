"""The first cold population beyond the proven uniform bound.

Run the literal eight-rule program to the chosen target configuration.
A separate Rule 30 prefix scan checks the four physical rails of each
data tile. This scan does not simulate every step of the bootstrap.
"""
from argparse import ArgumentParser

from research.track.spool.second import panels, source
from research.track.spool.track_spool import X, epoch


def depth(n):
    return max(0, n.bit_length()-1)//2+2


def cell(b):
    return "1"*10 + b + "1"*5 + "0001" + str(1-int(b))


def fixed(v, phase, d=None):
    if d is None:
        d = depth(len(v))
    if phase not in (0, 4) or any(b not in "01" for b in v):
        raise ValueError("Expected a binary tail and phase 0 or 4.")
    if d < 1 or len(v) >= 4**(d-1):
        raise ValueError("Need len(tail) < 4^(d-1).")
    return ("000" + "1"*15 + "".join(map(cell, v)) + "1"*(1 if phase else 17)
            + "0"*(4**d-2-4*len(v)))


def agenda(v, phase):
    return ("0"*15 + "".join("0"*16 + ("01"*8 if b == "1" else "0"*16) for b in v)
            + "0"*(1 if phase else 17))


def inspect(bits, v, *, literal=False):
    rows = panels(bits, 3, literal)
    for j, b in enumerate("1"+v):
        position = 2 if not j else 28+21*(j-1)
        row = rows[position].west
        pins = tuple(row[k] for k in (7, 0, 8, 1))
        if pins != (int(b), 1-int(b), 1, 0):
            raise AssertionError((j, pins))
        yield pins


def records(bits):
    return "".join(X[int(b)] for b in bits)


def replay(v, phase, d=None):
    if d is None:
        d = depth(len(v))
    bits = fixed(v, phase, d)
    tape = source(bits, d)
    pops = 0
    for turn in range(3*d+8+1):
        if turn == 3*d+3 and tape != (records(agenda(v, phase)), 0):
            raise AssertionError("Agenda mismatch")
        if turn == 3*d+8 and tape != (records("0"+v), phase):
            raise AssertionError("Target mismatch")
        yield turn, pops, tape
        if turn < 3*d+8:
            for _ in range(2):
                pops += len(tape[0])
                tape = epoch(*tape)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tail", help="target tail after the leading 0")
    parser.add_argument("--phase", choices=(0, 4), type=int, default=4)
    parser.add_argument("--literal", action="store_true", help="scan a finite 3-panel board literally")
    args = parser.parse_args()
    v = args.tail
    d = depth(len(v))
    try:
        bits = fixed(v, args.phase, d)
    except ValueError as error:
        parser.error(str(error))
    print(f"d={d}  useful width {len(bits)}  cold count {bits.count('0')}")
    print("Control and data rails  b !b 1 0")
    for j, row in enumerate(inspect(bits, v, literal=args.literal)):
        print(f"{j:3}                     {' '.join(map(str, row))}")
    print("Literal cyclic-tag execution")
    for t, elapsed, (w, p) in replay(v, args.phase, d):
        print(f"turn {t:3}  commands {elapsed:10}  phase {p}  tape bits {len(w):8}")
    print(f"Reached 0{v} at phase {args.phase}.")


if __name__ == "__main__":
    main()
