"""Read two raw writes at every crossing, then compare whole input families."""

from functools import lru_cache
from itertools import product

from research.coupler.stripe_abacus.coupler_stripe_abacus import RESTORE
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

TAPS = (3, 8, 29, 400, 87867)


@lru_cache(None)
def codebook(width):
    """Find the exact phase-aligned orbit of the required incoming prefix."""
    if width not in (3, 4, 5):
        raise ValueError("the finite replay supports widths 3 through 5")
    last = TAPS[width-1]
    length = max(last, 112)+1
    period = 1 << width
    epoch = 192+8*(last-1)*(period//2)
    mask = (1 << length)-1
    z = 1
    # A repeated entire prefix is a recurrence certificate for this dynamics.
    prev = None
    when = 0
    while when < epoch and z != prev:
        prev = z
        for _ in range(period):
            z = ((z << 2) ^ ((z << 1) | z)) & mask
        when += period
    if when > epoch or (epoch-when) % period:
        raise AssertionError("missed the reference phase")
    rows = []
    for _ in range(period):
        rows.append(format(z, f"0{length}b")[::-1])
        z = ((z << 2) ^ ((z << 1) | z)) & mask
    if z != int(rows[0][::-1], 2):
        raise AssertionError("unsettled prefix")
    # Independently verify each reported tap by locating the first difference.
    for k, t in enumerate(TAPS[:width]):
        if next(i for i, (a, b) in enumerate(zip(rows[0], rows[1 << k])) if a != b) != t:
            raise AssertionError(("unexpected tap", k))
    return tuple(rows)


def install(a, b, width):
    if min(a, b) < 0:
        raise ValueError("use nonnegative operands")
    code = codebook(width)
    patch = str(b%2)+"0"*(2*b+1+b%2)+code[a%len(code)]
    edge = len(patch)+1
    return Row(patch+str(edge%2), start=1, left="10", right="10" if edge%2 else "01")


def crossing(k):
    t, lane = divmod(TAPS[k]-1, 2)
    return t, t+2+lane


def replay(a, b, width, backend="auto"):
    """Return increasing prefixes cut at the collision origin."""
    field = install(a, b, width)
    front = b+b%2
    windows = {j: 17 for j in range(54)}
    for k in range(width):
        t, j = crossing(k)
        for d in range(3):
            windows[t+d] = max(windows.get(t+d, 0), j+3)
    dates = sorted(windows)
    engine, frames = sample(field, [(b+t, front, windows[t]) for t in dates], backend)
    rows = dict(zip(dates, frames))
    inputs, pins, writes = [], [], []
    for k in range(width):
        t, j = crossing(k)
        first, after, final = rows[t], rows[t+1], rows[t+2]
        old = int(first[j])
        pin = int(first[j+2])
        write = int(after[j+1])
        new = int(final[j])
        if first[j+1] != "0" or after[j] != "0":
            raise AssertionError(("guard", k))
        if write != old ^ pin or new != int(after[j-1]) ^ write:
            raise AssertionError(("write", k))
        inputs.append(old)
        pins.append(pin)
        writes.append(write)

    d1 = next(u for u in range(9) if rows[u][1:3] == "01")
    d2 = next(u for u in range(10) if rows[d1+u][3:5] == "01")
    d8 = next(u for u in range(54) if rows[u].startswith("10"*8+"1"))
    if (d1, int(rows[d1][7]), d2, d8) != (
            4+4*writes[0], writes[1], 5+4*writes[1], RESTORE[(a+b)%8]):
        raise AssertionError("strand writes disagree with the physical delays")
    return engine, tuple(inputs), tuple(pins), tuple(writes), rows


def audit(width=4, b=3, backend="auto"):
    """Exhaust each logical history, checking distinct physical experiments."""
    runs = [replay(a, b, width, backend) for a in range(1 << width)]
    if len({x[3] for x in runs}) != len(runs):
        raise AssertionError("result histories are not a permutation")
    weights = []
    for k in range(width):
        t, j = crossing(k)
        table = {}
        uses = set()
        for a, (_, inputs, pins, history, rows) in enumerate(runs):
            w = history[:k]
            if table.setdefault(w, inputs[k]) != inputs[k]:
                raise AssertionError(("nonfunctional target", k))
            uses.add((w, pins[k]))
            _, _, _, other, second = runs[(a+(1 << k)) % len(runs)]
            if history[:k] != other[:k]:
                raise AssertionError("earlier write changed")
            for dt, site in enumerate((j+2, j+1, j)):
                x, y = rows[t+dt], second[t+dt]
                if x[:site] != y[:site] or x[site] == y[site]:
                    raise AssertionError(("first differing cell", k, dt))
        weight = sum(table.values())
        if len(uses) != 2 << k or weight%2 != 1:
            raise AssertionError(("parity or coverage", k, weight, len(uses)))
        for i in range(k):
            if not any(table[w[:i]+(0,)+w[i:]] != table[w[:i]+(1,)+w[i:]]
                       for w in product(range(2), repeat=k-1)):
                raise AssertionError(("inessential history bit", i, k))
        weights.append(weight)
    return runs[0][0], tuple(weights)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--width", type=int, default=4, choices=(3, 4, 5))
    parser.add_argument("--distance", type=int, default=3)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, weights = audit(args.width, args.distance, args.backend)
    print(f"{name}  histories={1 << args.width}  distance={args.distance}")
    for k, weight in enumerate(weights):
        t, j = crossing(k)
        print(f"k={k}  crossing={t}  strand={j-t}  truth table weight={weight}")
