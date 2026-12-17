"""Positional pulse instructions for arbitrarily many sparse-tag records."""

from argparse import ArgumentParser

from research.forward_loom.record.forward_loom_record import schedule


def runs(xs):
    """Yield a short word and its multiplicity. All weights are powers of two."""
    if set(xs) - set("UDE"):
        raise ValueError("expected U, D and E")
    yield "1", 1
    m, a = 2, 1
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
    return 4*((1 << n) - 1)


def total(xs, bit):
    """Predict the score by the instruction rules without allocating the row."""
    h = 0
    for block, n in runs(xs):
        if block == "-":
            bit ^= 1
        else:
            h += n * block.count(str(int(bit)))
    return h


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("xs", help="all interior frames")
    args = parser.parse_args()
    print("contact strobe", hex(schedule(args.xs+"E")))
    print("threshold", limit(len(args.xs)))
    for b in (0, 1):
        print("leading frame", "DE"[b], "score", total(args.xs, b))
