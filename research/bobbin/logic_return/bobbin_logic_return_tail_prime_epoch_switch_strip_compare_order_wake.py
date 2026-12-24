"""Track the first difference at two dates of one unmodified Rule 30 orbit."""

from collections import Counter
from dataclasses import dataclass

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order as order
from research.general.orbits.orbits import sample


WEST = 16


@dataclass(frozen=True)
class Relay:
    lag: int  # in five-tick cycles
    start: int  # in ticks after the terminal lead begins
    depth: int
    passes: int

    def address(self):
        return (self.lag, self.start % 5, self.depth, self.passes)


def record(cells, q, cycles, width, backend="auto"):
    if cycles < 1 or width < 2:
        raise ValueError("expected a positive cycle count and at least two rays")
    cells = tuple(cells)
    row = order.layout(cells, q, backend)
    stages = order.complete(cells)
    n = sum(len(c.digits()) for c in stages)
    r = 2*len(stages)
    windows = [(n+t, r+2*(t//5)-n-t-WEST, WEST+1+width) for t in range(5*cycles+1)]
    engine, trace = sample(row, windows, backend)
    for c in cells:
        q = c.reference(q)
    for m, bits in enumerate(trace[::5]):
        if bits[WEST+1:WEST+3] != f"{q ^ (m%2)}1":
            raise AssertionError(("register", m, bits))
    return engine, n, r, trace


def scan(trace, p):
    if p <= 0 or 5*p >= len(trace)-1:
        raise ValueError("lag must be positive and leave time for at least one update")
    start, first, relays = None, None, []
    for t in range(len(trace)-5*p-1):
        a, b = trace[t], trace[t+5*p]
        difference = int(a, 2) ^ int(b, 2)
        if not difference:
            # The first difference is beyond the sampled width.
            start = first = None
            continue
        k = len(a)-difference.bit_length()
        if k <= WEST or a[k] == b[k] or a[:k] != b[:k]:
            raise AssertionError(("locator", t, p, k))
        j = k-WEST+2*(t//5)
        if first is not None and j != first:
            raise AssertionError(("lost pass", t, first, j))
        if start is None:
            start, first = t, j
        target = k - 2*int(t%5 == 4)
        u, v = (trace[t+1+i][target] for i in (0, 5*p))
        left, center = a[k-2:k]
        if center == "0":
            wanted = tuple(str(int(left) ^ int(bits[k])) for bits in (a, b))
            if (u, v) != wanted or u == v:
                raise AssertionError(("pass", t, p, k, u, v))
        else:
            if u != v or u == left:
                raise AssertionError(("mask", t, p, k, u, v))
            if t-start >= 2:
                relays.append(Relay(p, start, first-2*(start//5), t-start))
            start = first = None
    return relays


def repeated(trace, lags):
    out = Counter()
    for p in lags:
        out.update(r.address() for r in scan(trace, p))
    return {address: count for address, count in out.items() if count > 1}


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for a, b in ((3, 1), (1, 3)):
        program = order.compare(a, b), order.write(2, 1, 0)
        engine, n, r, trace = record(program, 0, 240, 512, args.backend)
        print(f"{engine}  A={a}  B={b}  lead starts at tick {n}, ray {r}")
        for p in (2, 4, 8, 16):
            visits = repeated(trace, [p])
            if visits:
                address = max(visits, key=lambda v: (visits[v], v[2]))
                print(f"p, phase, depth, passes = {address}   visits = {visits[address]}")
