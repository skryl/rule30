"""First complete clearance after a length-only lower bound."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import launch
from research.coupler.corridor_live.coupler_corridor_live import P
from research.general.rule30.rule30 import binary


@dataclass(frozen=True)
class Alignment:
    rank: int
    age: int
    earliest: int
    depth: int
    delivered: int
    eligible_gap: int


def fit(tape, r=0):
    tape = binary(tape)
    if r < 0:
        raise ValueError("nonnegative scale required")
    e = launch(0, tape)
    n = (len(tape)+68)//100
    j = 780*n+202
    q = 1 << (30*n+107+10*r)
    # Direct search among consecutive full clearances, independent
    # of the closed form used by the Lean construction.
    for k in range(q+1, q+34):
        t = P*((k << j)-e)
        d, residue = divmod(t, 33)
        if residue == 2:
            if k != q+1+(25*e+2) % 33:
                raise AssertionError("incorrect first clearance")
            return Alignment(j, e, t, d, k % 2, (33*P) << j)
    raise AssertionError("no clearance")


def triple(n, j, floor, phase):
    from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import load
    if n < 0 or j < 3*(25*n+26) or floor < 0 or not 0 <= phase < 33:
        raise ValueError("out of range")
    out = []
    for tail in ("00000", "01001", "11011"):
        e = launch(0, load("0"*(5*n)+tail))
        low = (e+floor-1)//(1 << j)+1
        out.append(next(k << j for k in range(low, low+33)
                        if ((k << j)-e) % 33 == phase))
    return tuple(out)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("raw")
    parser.add_argument("--scale", type=int, default=0)
    args = parser.parse_args()
    y = fit(args.raw, args.scale)
    print("rank", y.rank, "contact bits", y.earliest.bit_length(), "pin", y.delivered)
