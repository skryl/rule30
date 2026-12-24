"""A second bit reaches the following write behind its incoming address."""

from argparse import ArgumentParser
from research.coupler.stripe_select.coupler_stripe_select_code import prepare
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def replay(program, b, backend="auto", tail=""):
    """Return raw ten-cell packets and the four sites one tick later."""
    if b not in (0, 1) or len(program) < 2 or set(tail)-{"0", "1"}:
        raise ValueError("need two or more entries, a binary address and a binary tail")
    tape = prepare(program)
    x = Row(tape+str(b)+"1"+tail)
    t, j = 0, len(tape)
    windows = []
    for d, *_ in program:
        t += d
        j -= 2*d
        windows.extend([(t, j+t, 10), (t+1, j+t+1+4, 4)])
    engine, frames = sample(x, windows, backend)
    reports, prev, t = [], None, 0
    for i, (d, p, q, f) in enumerate(program):
        t += d
        cells, mixed = frames[2*i:2*i+2]
        u, v = p ^ b, q ^ (1-b)
        address = (p if b else q) ^ f
        if cells[:7] != f"{address}1{u}{u}0{v}{v}":
            raise AssertionError((i, "ordinary write", cells))
        if prev is not None:
            a = 1-prev
            if cells[7:] != f"{b&a}{a}{b}":
                raise AssertionError((i, "delayed signal", cells))
            if mixed != f"{v}{(1-v)&b&a}{v^a}{b^a}":
                raise AssertionError((i, "joint operation", mixed))
        reports.append((t, cells, mixed))
        prev, b = u, address
    return engine, reports


def reset(k, p=0, f=1, a=0):
    """Pass an unknown bit k times. Force a constant address, then read the bit."""
    if k < 0:
        raise ValueError("negative prefix length")
    return [(64, 1, 0, 0)]*k + [(64, p, p, f), (64, a, f, 1)]


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--prefix", type=int, default=3)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    program = reset(args.prefix)
    for b in (0, 1):
        engine, records = replay(program, b, args.backend)
        t, cells, mixed = records[-1]
        print(f"{engine}  input {b}  tick {t}: {cells[:7]} {cells[7:]}  "
              f"tick {t+1}, site {t+1+6}: {mixed[2]}")


if __name__ == "__main__":
    main()
