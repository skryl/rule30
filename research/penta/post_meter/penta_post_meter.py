"""Finite witnesses for the stationary observation lower bounds."""

from argparse import ArgumentParser

from research.penta.post.penta_post import polarity, trace
from research.general.rule30.rule30 import binary, compile_trace


def wire(wanted, mask):
    """Prescribe all readings through a fixed horizon."""
    q = ""
    for bit in binary(wanted):
        q += str(int(bit) ^ mask(q))
    return compile_trace(q)


def echo(depth, j):
    """One eastern high at time depth, followed by a dark station."""
    if not 1 <= j <= depth:
        raise ValueError("expected 1 <= j <= depth")
    wanted = "0"*(depth-j)+"1"+"0"*(depth+j)
    return wire(wanted, lambda q: polarity(q, depth) if len(q) < depth else 0)


def sparse(dates, wanted, free, mask):
    """Fixed assignments at all western cells except selected dates."""
    free, wanted = binary(free), binary(wanted)
    if len(dates) != len(wanted) or dates != sorted(set(dates)):
        raise ValueError("one report per increasing date")
    if dates and not 0 <= dates[0] <= dates[-1] < len(free):
        raise ValueError("date outside the western patch")
    assignments = dict(zip(dates, wanted))
    bits = "".join(assignments.get(i, bit) for i, bit in enumerate(free))
    return wire(bits, lambda q: mask(q) if len(q) in assignments else polarity(q, 0))


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--depth", type=int, default=8)
    d = ap.parse_args().depth
    if d < 2:
        ap.error("depth must be at least 2")
    print(" j western preparation | site zero from D | site one from D+1")
    for j in range(2, d+1):
        row = echo(d, j)
        pair = list(row.cone(0, 1, 2*d))
        q = trace(row, 2*d)
        east = "".join(str(b) for _, b in pair[d+1:])
        print(f"{j:2} {row.data} | {q[d:]} | {east}")


if __name__ == "__main__":
    main()
