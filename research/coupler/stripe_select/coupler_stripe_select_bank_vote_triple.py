"""Test recurrent three-cell Toffoli and all consecutive handoff pairs."""

from argparse import ArgumentParser
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank_vote import seed
from research.coupler.stripe_select.coupler_stripe_select_bank_vote_depth import TAG
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def literal(c, a, b):
    """Choose initial sites -7, -6, -5 for the desired first opening."""
    low = c ^ (a | (1-b)), a ^ (1-b), 1-b
    return Row("".join(map(str, low))+"0000"+seed(1, 1, 1).data, -7)


def observe(row, visits, gates, backend="auto"):
    if visits <= 0 or gates < 3:
        raise ValueError("supply a positive visit count and at least three handoffs")
    lo = -gates-8
    width = 32-lo
    horizon = 4*gates+16
    starts = [4096+8192*i for i in range(visits)]
    ticks = sorted({s+t for s in starts for t in range(horizon+1)} | {s+4096 for s in starts})
    engine, frames = sample(row, [(t, t+lo, width) for t in ticks], backend)
    table = dict(zip(ticks, frames))

    def gate(s):
        if table[s][3-lo:] != TAG or table[s][-3-lo] != "1":
            raise AssertionError("missing short marker")
        triples = []

        def data(t, i):
            return tuple(map(int, table[s+t][i-2-lo:i+1-lo]))

        i = -5
        for t in range(6, horizon):
            if table[s+t][i+1-lo] == "0":
                x, y, z = data(t, i)
                result = data(t+1, i-1)[2]
                if result != y ^ z:
                    raise AssertionError(("first handoff", s, t))
                if triples:
                    _, (u, a, b) = triples[-1]
                    if result != u ^ (a & b):
                        raise AssertionError(("Toffoli target", s, t))
                triples.append((t, (x, y, z)))
                i -= 1
                if len(triples) == gates:
                    break
        if len(triples) != gates:
            raise AssertionError("insufficient finite observation interval")
        first, (c, a, b) = triples[0]
        last = triples[1][0]+1
        if (first, last) != (7, 9+2*b):
            raise AssertionError("wrong arrival times")
        if table[s+first][-4-lo:2-lo] != "000001":
            raise AssertionError("wrong suffix")
        if data(6, -5)[2] == b:
            raise AssertionError("missing waiting inversion")
        target = c ^ (a & b)
        if data(last, -5) != (target, a, b):
            raise AssertionError("controls were not restored")
        if data(4096, -5) != (target ^ (1-a), a ^ (1-b), b):
            raise AssertionError("wrong handoff to the deep scan")
        return c, a, b, target, last

    return engine, [gate(s) for s in starts]


def replay(c, a, b, visits=3, gates=64, backend="auto"):
    engine, events = observe(literal(c, a, b), visits, gates, backend)
    for n, result in enumerate(events):
        if result[:3] != (c, a ^ (n % 2), b ^ (n % 2)):
            raise AssertionError("unexpected open-tick inputs")
    return engine, events


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--visits", type=int, default=3)
    parser.add_argument("--gates", type=int, default=64)
    args = parser.parse_args()
    for pins in product(range(2), repeat=3):
        engine, events = replay(*pins, args.visits, args.gates, args.backend)
        print(engine, pins, events)


if __name__ == "__main__":
    main()
