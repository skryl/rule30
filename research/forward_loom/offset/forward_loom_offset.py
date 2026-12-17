"""Length-only schedule for the two-operand generated data selector."""

from argparse import ArgumentParser

from research.forward_loom.balance.forward_loom_balance import record
from research.forward_loom.select.forward_loom_select import plan as reference_plan, raw as selection

BLOCK = "UUDD"


def raw(d, m, n, bit):
    if min(m, n) < 0:
        raise ValueError("expected nonnegative arm lengths")
    return selection(d, BLOCK*m+"D"+BLOCK*n+"U", bit)


def schedule(length):
    """Use the chronological length alone, including for the spacing."""
    if length <= 0 or length % 28:
        raise ValueError("expected a positive multiple of 28")
    number = length//28
    depth = (number & -number).bit_length()-1
    total = ((number >> depth)-3)//2
    if total < 0:
        raise ValueError("expected an odd factor of at least three")
    example = raw(depth, (total+1)//2, total//2, 1)
    _, _, index, age = reference_plan(example)
    return depth, total, index, age


def script(w):
    """Read just the U position in each selected interior frame."""
    d, count, _, _ = schedule(len(w))
    k = 14*(1 << d)
    xs = "".join("U" if w[(i+4)*k-7] == "1" else "D" for i in range(4*count+2))
    return "111"+record(xs), 2*len(xs)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("depth", type=int)
    parser.add_argument("m", type=int)
    parser.add_argument("n", type=int)
    args = parser.parse_args()
    tape = raw(args.depth, args.m, args.n, 0)
    d, blocks, i, z = schedule(len(tape))
    work, threshold = script(tape)
    print("spacing", 1 << d, "blocks", blocks, "command", i, "strobe bits", z.bit_length())
    print("threshold", threshold, "instructions", work)
