"""The external reader works unchanged on one moving step function.

The synthetic field is independent of Rule 30. Each row consists of
all ones through the endpoint, then all zeros. The wall waits or moves
west one cell. Its motion repeats with a fixed period.
"""

from argparse import ArgumentParser

from research.bobbin.relay import bobbin_relay_rail_twin_gated_bundle_chain_probes as probes
from research.general.orbits.orbits import sample


def clock(d):
    if d <= 0:
        raise ValueError("divisor must be positive")
    p = d+1
    width = 21796+1687*d
    ticks = (14850+1140*d)*p+15
    return p, width, ticks


def endpoint(d, i, t):
    p, width, ticks = clock(d)
    q, r = divmod(p*(t-15*i), ticks)
    # First stop at offset 1120, then at the full record width.
    a = 340*p-15
    b = p*width-ticks-a
    rise = min(r, a) + min(max(0, r-780*p-15), b)
    return t+407-q*width-(r+rise)//p


def field(d, i):
    return lambda v: v.site <= endpoint(d, i, v.tick)


def run(table, i, count):
    """Use only the wall and the unmodified contact reader."""
    cell = field(len(table), i)
    p = probes.Port()
    for _ in range(count):
        f, v = probes.instruction(cell, p, table)
        yield f, v
        p = v.end


def compare(table, i, count, *, backend="auto"):
    """Collect the queries made on the wall, then replay every one on Rule 30."""
    if count < 1 or i < 0:
        raise ValueError("need positive count and nonnegative input")
    d = len(table)
    wall = field(d, i)
    reads = {}

    def cell(p):
        reads[p] = wall(p)
        return reads[p]

    trace = []
    p = probes.Port()
    for _ in range(count):
        f, v = probes.instruction(cell, p, table)
        trace.append((f, v))
        p = v.end
    queries = sorted(reads)
    row = probes.flow.machine(d, i)
    engine, bits = sample(row, [(p.tick, p.site, 1) for p in queries], backend)
    actual = dict(zip(queries, (b == "1" for b in bits)))
    if actual != reads:
        raise ValueError("different probe reports")
    p = probes.Port()
    for pair in trace:
        if probes.instruction(actual.__getitem__, p, table) != pair:
            raise ValueError("different return")
        p = pair[1].end
    return engine, len(reads), p


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=int)
    parser.add_argument("steps", type=int)
    args = parser.parse_args()
    print(compare(((1, 0), (1, 2)), args.input, args.steps))


if __name__ == "__main__":
    main()
