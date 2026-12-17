"""Inspect a counter's physical feedback and recover every lower digit."""
import argparse

from research.general.counter.fanout import advance, code
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def restore(taps, source):
    """Run the two adjacent diagonal equations backward in space."""
    n = len(taps)-1
    if len(source) != 1 << n:
        raise ValueError("supply a full period of the control")
    farther = [0]*len(source)
    near = list(map(int, source))
    bits = {}
    for j in range(taps[-1]-2, -1, -1):
        bits[j] = near[0]
        farther, near = near, [farther[(k+1) % len(source)] ^ (u | v)
                               for k, (u, v) in enumerate(zip(near, farther))]
    return "".join(map(str, (bits[j] for j in taps[:-1])))


def truth(n, backend="auto"):
    """Sample one settled cycle from a single 1 with two blank tails."""
    if n < 0:
        raise ValueError("negative arity")
    table = code(n+1)
    j, p = table.taps[-1], 1 << n
    start = (j-1)*p
    windows = [(t, -t, j+1) for t in range(start, start+3*p)]
    _, patches = sample(Row("1"), windows, backend)
    raw = [a[-3:] for a in patches]
    source = "".join(x[0] for x in raw)
    assert source[:p] == source[p:2*p] and source[:p].count("1") % 2
    values = {}
    for i, (a, b) in enumerate(zip(raw[:2*p], raw[1:])):
        w = restore(table.taps, source[i:i+p])
        bit, guard, before = map(int, a)
        after = int(b[2])
        assert guard == 0 and after == bit ^ before
        key = w+str(before)
        # Independent consistency check on the code and phase.
        assert key == "".join(patches[i][k] for k in table.taps)
        assert table.seeds[key] == int(patches[i][::-1], 2)
        if i >= p:
            assert w in values and bit == values[w]
            assert raw[i-p][2] != a[2]
        else:
            assert w not in values
            values[w] = bit
        yield start+i, w, bit, before, after


def force(n, d, ticks):
    """Flip only tap n at a settled checkpoint and track a farther pair."""
    if min(n, d) < 0 or ticks < 1:
        raise ValueError("need nonnegative indices and positive ticks")
    tap = code(n+1).taps[-1]
    start = (tap-1)*(1 << n)
    j = tap+d
    mask = (1 << (j+2))-1
    x = 1
    for _ in range(start):
        x = advance(x, mask)
    y = x ^ (1 << tap)
    misses = 0
    for t in range(start, start+ticks):
        assert (x ^ y) >> tap & 1
        a, b = (x >> j) & 3, (y >> j) & 3
        misses = 0 if a != b else misses+1
        assert misses <= d
        yield t, j-t, a, b
        x, y = advance(x, mask), advance(y, mask)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arity", type=int)
    parser.add_argument("--distance", type=int, help="single-bit intervention")
    parser.add_argument("--ticks", type=int, default=50)
    parser.add_argument("--backend", default="auto",
                        choices=["auto", "python", "scalar", "avx2", "avx512"])
    args = parser.parse_args()
    if args.distance is not None:
        print("    tick      site  original  altered")
        for t, j, a, b in force(args.arity, args.distance, args.ticks):
            print(f"{t:8d}  {j:8d}  {a:8b}  {b:7b}")
    else:
        print("    tick  lower digits  source  target  next")
        for t, w, bit, before, after in truth(args.arity, args.backend):
            print(f"{t:8d}  {w:>12}  {bit:6d}  {before:6d}  {after:4d}")
