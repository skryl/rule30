"""Symbolic schedule for a generated, unmarked sparse-tag selection bit."""

from argparse import ArgumentParser

from research.forward_loom.lift.forward_loom_lift import decode, lift
from research.forward_loom.record.forward_loom_record import FIRST, LAST, weights
from research.general.sparse_tag.sparse_tag import write


def raw(d, xs, b):
    if b not in (0, 1):
        raise ValueError("expected a bit")
    return write(lift(d, "DD"+"DU"[b]+xs+"E"))


def plan(w):
    """Discard the two leading data slots exposed by the lift decoder."""
    d, line = decode(w)
    if len(line) < 2 or line[0] != "D" or line[1] not in "DU":
        raise ValueError("expected a selection line")
    xs = line[2:]
    i = 2*len(w)-14*(len(xs)+4)+14
    a = weights(lift(d, "DDU"+xs+"E"), FIRST, 42)+1
    z = 1198375 + (weights(xs+"EDD", LAST, 21) << 21)
    return d, xs, i, (z << (3*i))-a


def runs(xs):
    """Run-length representation of the score script after the contact."""
    if set(xs) - set("UDE"):
        raise ValueError("expected U, D and E")
    yield "1", 4
    m, a = 4, 1
    for token in xs:
        if token == "E":
            a = m
        yield ("0" if token == "D" else "1"), 4*a
        yield "01", 2*(m-a)
        if token == "D":
            yield "-", 1
        m *= 2
    for token in xs:
        if token != "D":
            yield "-", 1


def limit(n):
    return 8*((1 << n) - 1)


def total(xs, bit):
    """Predict a score without allocating any physical row."""
    hits = 0
    for block, n in runs(xs):
        if block == "-":
            bit ^= 1
        else:
            hits += n * block.count(str(int(bit)))
    return hits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("depth", type=int)
    parser.add_argument("xs", help="interior U/D/E frames")
    args = parser.parse_args()
    w = raw(args.depth, args.xs, 0)
    depth, x, i, age = plan(w)
    print("passes", depth, "command", i, "strobe bits", age.bit_length())
    for b in (0, 1):
        print("generated", "DU"[b], "score", total(x, b), "threshold", limit(len(x)))
