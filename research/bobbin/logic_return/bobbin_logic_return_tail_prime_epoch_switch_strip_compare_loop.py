"""Read and independently check a returning two-timer operation in Rule 30."""

from dataclasses import dataclass

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare as compare
from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_train as train
from research.general.orbits.orbits import sample


@dataclass(frozen=True)
class Visit:
    tick: int
    site: int
    p: int
    q: int
    ports: str
    write: str


def walk(row, backend="auto"):
    """Each move uses only two consecutive observations at the current site."""
    t = j = 0
    size = 4
    while True:
        # Batch the possible observation sites. All steps take multiples of 16
        # ticks, at speeds between -1/2 and +1. No input counts are consulted.
        lo, origin = t, j
        windows = [(lo+gap+phase, origin-gap//2+4, gap+gap//2+7)
                   for gap in range(0, 16*size, 16) for phase in (3, 4, 8, 9)]
        _, rows = sample(row, windows, backend)
        while t < lo + 16*size:
            i = 4*((t-lo)//16)
            off = j-origin+(t-lo)//2
            p, q = int(rows[i][off]), int(rows[i+1][off])
            ports = rows[i+2][off+5:off+7]
            write = rows[i+3][off+5:off+7]
            yield Visit(t, j, p, q, ports, write)
            if not (p or q):
                return
            t += 32*p + 16*q
            j += 16*q - 16*p
        size = min(64, size*2)


def replay(a, b, d, payload, backend="auto"):
    row = compare.layout(a, b, 1, d, payload)
    steps = list(walk(row, backend))
    if len(steps) != 1 + max(a, b):
        raise AssertionError("wrong return count")
    body = train.register(1, d) + payload
    windows, expected, other, inverted = [], [], [], []
    for k, item in enumerate(steps):
        u, r = min(a, k), min(b, k)
        p, q = int(k < a), int(k < b)
        t, j = 32*u + 16*r, 16*(r-u)
        ports = f"{p ^ q}{q | d}"
        write = f"{p}{p}" if q else f"{d}{d ^ p}"
        wanted = Visit(t, j, p, q, ports, write)
        if item != wanted:
            raise AssertionError(("position or local operation", k, item, wanted))
        if body[:11] != train.register(1, d):
            raise AssertionError(("receiver", k))
        residual = compare.layout(a-u, b-r, 1, d, body[11:])
        expected.append(residual.data[9:] + "000")
        windows.append((t, j + residual.start + 9, len(expected[-1])))
        if not p:
            # Re-run the other program from its own initial row. No edits
            # are made in flight. The moving comparison and write both flip.
            other.extend([(t+3, j+4, 1), (t+4, j+4, 1), (t+9, j+9, 2)])
            inverted.extend(["0", str(1-q), f"{1-int(write[0])}{write[1]}"])
        for _ in range(4*p + 2*q):
            body = train.send(body)
    engine, actual = sample(row, windows, backend)
    for window, bits, wanted in zip(windows, actual, expected, strict=True):
        if bits != wanted:
            raise AssertionError(("surviving interval", window))
    if other:
        twin = compare.layout(a, b, 0, d, payload)
        _, actual = sample(twin, other, backend)
        if actual != inverted:
            raise AssertionError("alternate program")
    return engine, steps, len(body)-11


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", nargs="?", type=int, default=40)
    parser.add_argument("b", nargs="?", type=int, default=57)
    parser.add_argument("--data", type=int, default=1)
    parser.add_argument("--payload", default="1001011")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, steps, size = replay(args.a, args.b, args.data, args.payload, args.backend)
    print(f"{name}  a={args.a}  b={args.b}  D={args.data}  moves={len(steps)-1}  store={size}")
    for i, item in enumerate(steps):
        if i and (item.p, item.q) == (steps[i-1].p, steps[i-1].q):
            continue
        print(f"step={i}  tick={item.tick}  site={item.site}  PQ={item.p}{item.q}  "
              f"ports={item.ports}  write={item.write}")
