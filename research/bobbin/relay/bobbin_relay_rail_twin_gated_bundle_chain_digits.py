"""Successive physical quotients and remainder reports from one Rule 30 seed.

All requests use ordinary time and physical sites of the original orbit.
The reader decides when to look. It never resets a cell or loads a quotient.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.relay import bobbin_relay_rail_twin_gated_bundle_chain_flow as flow
from research.general.orbits.orbits import sample


class Port(NamedTuple):
    tick: int = 0
    site: int = 408

    def relative(self, t, x):
        return self.tick+t, self.site-408+x, 1


class Visit(NamedTuple):
    entry: Port
    stage: int
    lag: int
    digit: int
    exit: Port


def advance(p, d, r, z):
    """Use the low's index and bounded lag only."""
    if d <= 0 or r < 0 or not 0 <= z < d:
        raise ValueError("invalid trigger")
    stages = 2*(r+z)+d+1
    delay = 15*(r+1+(z > 0))
    return Port(p.tick+(14850+1140*d)*stages+delay,
                p.site-(6946+547*d)*stages+delay)


def visits(row, d, count, *, backend="auto"):
    """Look for consecutive events, without knowing the initial number."""
    if d < 1 or count < 0:
        raise ValueError("bad divisor or visit count")
    p = Port()
    for _ in range(count):
        first, stop = 0, 1
        while True:
            windows = [p.relative(*flow.gate(d, k)) for k in range(first, stop)]
            _, bits = sample(row, windows, backend)
            if "0" in bits:
                r = first+bits.index("0")
                break
            first, stop = stop, 2*stop
        windows = [p.relative(*flow.lag_bit(d, r, k)) for k in range(d)]
        _, bits = sample(row, windows, backend)
        z = bits.index("1")
        out = advance(p, d, r, z)
        yield Visit(p, r, z, (d-z) % d, out)
        p = out


def replay(row, d, reports, bound, *, backend="auto"):
    """Recheck a proposed transcript on a single forward light cone.

    The extra unary reads, including the last returned port, are diagnostics.
    The bound budgets these windows only. It does not set any sample time in
    the report search.
    """
    if d <= 0 or bound < 0:
        raise ValueError("bad divisor or unary bound")
    p = Port()
    unary, expected = [], []

    def read_count(port):
        unary.append([(port.tick+15*k, port.site+15*k, 1) for k in range(bound+1)])
    read_count(p)
    for v in reports:
        r, z = v.stage, v.lag
        if v.entry != p or v.exit != advance(p, d, r, z) or v.digit != (-z) % d:
            raise ValueError("inconsistent visit")
        for k in range(r+1):
            expected.append((p.relative(*flow.gate(d, k)), str(int(k < r))))
        for k in range(z+1):
            expected.append((p.relative(*flow.lag_bit(d, r, k)), str(int(k == z))))
        p = v.exit
        read_count(p)
    windows = sorted({q for group in unary for q in group} | {q for q, _ in expected})
    engine, samples = sample(row, windows, backend)
    values = dict(zip(windows, samples))
    if any(values[q] != b for q, b in expected):
        raise ValueError("report disagrees with physical cells")
    return engine, tuple([values[q] for q in group].index("0") for group in unary)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("divisor", type=int)
    parser.add_argument("input", type=int)
    parser.add_argument("visits", type=int)
    args = parser.parse_args()
    row = flow.machine(args.divisor, args.input)
    records = tuple(visits(row, args.divisor, args.visits))
    for record in records:
        print(record)
    print(replay(row, args.divisor, records, args.input))


if __name__ == "__main__":
    main()
