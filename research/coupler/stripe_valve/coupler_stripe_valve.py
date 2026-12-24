"""Replay literal two-site loading, flight and pin-controlled writes."""

from itertools import product

from research.coupler.stripe_forge.coupler_stripe_forge import TAPS, layout
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def device(a, v, d, q, width):
    if any(bit not in (0, 1) for bit in (v, d, q)):
        raise ValueError("mode, target and guard must be binary")
    row, base, charge = layout(a, 1, width)
    j = 15+v
    if base != 16 or row.start != 0 or row.data[j:j+2] != "00":
        raise AssertionError("wrong initial location")
    text = row.data[:j]+str(int(d))+str(int(q))+row.data[j+2:]
    return Row(text, 0, row.left, row.right), charge


def trace(a, v, d, q, width=3, backend="auto"):
    """Read three eastbound rays on every tick, with separate early windows."""
    x, charge = device(a, v, d, q, width)
    dates = [charge+5+(tap-1)//2 for tap in TAPS[:width]]
    final = dates[-1]+1
    windows = [(t, 0, 24) for t in range(14)]
    windows += [(4, len(x.data)+3, 5)]
    windows += [(t, 15+v+t, 3) for t in range(final+1)]
    windows.sort()
    engine, values = sample(x, windows, backend)
    sites = [s for s in values if len(s) == 24]
    rim, = [s for s in values if len(s) == 5]
    rays = [s for s in values if len(s) == 3]
    early = [(2, 17, 1 ^ d ^ q), (7, 19, d ^ q), (8, 21, 1 ^ (d & q)),
             (10, 17, d | q), (10, 22, 1 ^ (d | q)), (13, 19, d & q)]
    for t, j, answer in early:
        if int(sites[t][j]) != answer:
            raise AssertionError(("early function", t, j))
    mark = next(i for i, b in enumerate(sites[4]) if int(b) == i % 2)
    if mark != (14 if d else 14+v if q else 17):
        raise AssertionError("wrong left marker")
    if rim != ("11010" if (len(x.data)+3) % 2 else "00101"):
        raise AssertionError("wrong right marker")
    for t in range(charge):
        expected = f"{d ^ ((v ^ (t % 2)) & q)}{q}0"
        if rays[t+4] != expected or int(rays[t+5][0]) != (int(expected[0]) ^ q):
            raise AssertionError(("flight", v, d, q, t))
    writes = {}
    for k, t in enumerate(dates):
        if (TAPS[k]-1) % 2 != v:
            continue
        before, guard, pin = map(int, rays[t])
        after = int(rays[t+1][0])
        if guard != q or after != before ^ (q | pin):
            raise AssertionError(("command", v, d, q, t))
        writes[k] = before, guard, pin, after
    return engine, rays, writes


def replay(a, width=3, backend="auto"):
    """Compare paired ordinary orbits, with no interventions."""
    pins = [None]*width
    by_key = {}
    for v in range(2):
        raw = {}
        for d, q in product(range(2), repeat=2):
            engine, raw[d, q], writes = trace(a, v, d, q, width, backend)
            for k, (old, guard, pin, result) in writes.items():
                if pins[k] not in (None, pin):
                    raise AssertionError("pin changed with loading")
                pins[k] = pin
                by_key[k, old, guard] = result
        for t, (x, y, z, w) in enumerate(zip(raw[0, 0], raw[1, 0], raw[0, 1], raw[1, 1])):
            if (x[0] == y[0] or z[0] == w[0] or x[1:] != y[1:] or z[1:] != w[1:]
                    or x[1] == z[1] or x[2] != z[2]):
                raise AssertionError(("lost literal distinction", v, t))
    if len(by_key) != 4*width:
        raise AssertionError("missing old target and guard combinations")
    return engine, tuple(pins)


def exhaustive(width=3, backend="auto"):
    if width not in (3, 4):
        raise ValueError("use width three or four")
    phases = {}
    for a in range(1 << width):
        engine, pins = replay(a, width, backend)
        phases[pins] = a
    if len(phases) != 1 << width:
        raise AssertionError("incomplete pin coverage")
    return engine, phases


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, choices=(3, 4), default=3)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, lookup = exhaustive(args.width, args.backend)
    print(f"{name}  pin words={len(lookup)}  initial rows replayed={8*len(lookup)}")
    print("phases in lexicographic pin order", *[lookup[w] for w in sorted(lookup)])
