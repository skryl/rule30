"""A length-only strobe at an actual first marked launch on the sensitive inputs."""

from argparse import ArgumentParser

from research.compass_queue.overview.compass_queue import launch
from research.forward_loom.balance.forward_loom_balance import record
from research.forward_loom.offset.forward_loom_offset import raw
from research.general.sparse_tag.sparse_tag import D, U


def dimensions(length):
    if length <= 0 or length % 28:
        raise ValueError("expected a positive multiple of 28")
    count = length // 28
    depth = (count & -count).bit_length() - 1
    total = ((count >> depth) - 3) // 2
    if total < 0:
        raise ValueError("expected an odd factor of at least three")
    return depth, total


def output(n, high):
    """Fixed alternating groups of UDD and DD."""
    return "".join((U if high ^ (k % 2) else "") + D + D for k in range(n))


def schedule(length):
    """The two rounded arms and the positive phase depend only on the length."""
    depth, total = dimensions(length)
    n, beta = divmod(total, 2)
    base = 2*length - 14*(4*total + 6)
    i = base + 98*n + 42*beta + 73
    tape = "1000" + D*(3+beta) + output(n, 1) + D + output(n, n % 2)
    reference = raw(depth, n+beta, n, beta)
    age = launch(3*i, tape) - launch(0, reference)
    return i, tape, age


def script(w):
    d, count = dimensions(len(w))
    k = 14*(1 << d)
    xs = "".join("U" if w[(j+4)*k-7] == "1" else "D" for j in range(4*count+2))
    return ("-" if count % 2 == 0 else "") + "111" + record(xs), 2*len(xs)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("length", type=int)
    args = parser.parse_args()
    j, v, z = schedule(args.length)
    print("command", j, "tap", 3*j+1, "strobe bits", z.bit_length())
    print("reference tape", v)
