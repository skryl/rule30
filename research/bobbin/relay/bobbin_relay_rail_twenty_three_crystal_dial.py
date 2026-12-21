"""Live dyadic register and two independent physical input pins.

The 20-cell eastern period supplies Q forever. Every check below runs
the unmodified Rule 30 row. The small integer update _clock is used to
construct the patch and to choose the probe positions before the run.
"""
from argparse import ArgumentParser
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_twenty_three_crystal_digit import (
    Q, PULSE, entrance,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

_WHEEL = 0xB436847C57B906921F8EDE4F3A5B2CDA2D015D1F1A6E4E38873CF79CB296
EAST = f"{(_WHEEL >> 80) & 0xfffff:020b}"[::-1]


def _clock(series: str, n: int, w: int, x: int = 0) -> int:
    mask = (1 << w) - 1
    field = tuple((1 << int(c)) - 1 for c in series)
    for _ in range(n):
        for u in field:
            x = (x ^ ((x << 1) | (x << 2) | u)) & mask
    return x


@lru_cache(maxsize=128)
def pin(k: int, series: str = Q) -> int:
    """The first changed ray after 2**k full periods."""
    if not isinstance(k, int) or k < 0 or not series.startswith("2"):
        raise ValueError("expected a natural scale and a pulse starting with 2")
    width = min(2*len(series)*(1 << k), 32)
    while not (x := _clock(series, 1 << k, width)):
        width *= 2
    return (x & -x).bit_length() - 1


@lru_cache(maxsize=128)
def phase(k: int, a: int, series: str = Q) -> int:
    v = pin(k + 1, series)
    base = _clock(series, 1 << k, v+1)
    return 0 if a == (base >> v) else base & ((1 << v)-1)


def finite(i: int, k: int, a: int, b: int) -> Row:
    """Explicit finite count source followed by the encoded pair."""
    v = pin(k+1)
    bits = entrance(i) + f"{phase(k, a) + (b << v):0{v+1}b}"[::-1]
    return Row(bits[::-1], 1-len(bits))


def chain(k: int, a: int, b: int, runs: int = 5, backend: str = "auto"):
    n = (runs-1) << k
    x = finite(n, k, a, b)
    u, v = pin(k), pin(k+1)
    w = 16+56*n
    sign = _clock(Q, 1 << k, v+1) >> v
    probes = [(t, t-w-r, 1) for j in range(runs)
              for t in [12*(j << k)] for r in (u, v)]
    engine, rows = sample(x, probes, backend)
    return engine, [(int(p) ^ sign) + 2*int(q) for p, q in zip(rows[::2], rows[1::2])]


@lru_cache(maxsize=128)
def wire(k: int, series: str = Q):
    """Return (literal input, target, selector polarity, patch with pins low)."""
    u, v = pin(k, series), pin(k+1, series)
    x, y = phase(k, 0, series), phase(k, 1, series)
    for j in range(u, v):
        m = (1 << (j+1))-1
        splice = (y & m) | (x & ~m)
        if _clock(series, 1 << k, v+1, splice) >> v:
            assert ((x ^ y) >> j) & 1
            return j, v, (x >> j) & 1, splice & ~(1 << j)
    raise AssertionError("the second endpoint must change the target")


def span(k: int):
    return 1 << (k + pin(k+1) + 1 - pin(k))


def board(k: int, a: int, b: int):
    u, v, _, stock = wire(k)
    return Row(f"{stock | (a << u) | (b << v):0{v+1}b}", -v, right=EAST)


def read(k: int, a: int, b: int, runs: int = 2, backend: str = "auto"):
    _, v, _, _ = wire(k)
    probes = [(t, t-v, 1) for j in range(runs)
              for t in [12*span(k)*j, 12*(span(k)*j + (1 << k))]]
    engine, rows = sample(board(k, a, b), probes, backend)
    return engine, "".join(rows)


@lru_cache(maxsize=128)
def signs(k: int):
    """One common date and three literal signs for the physical gate."""
    u, v, _, stock = wire(k)
    values = [_clock(Q, 1 << k, v+3, stock | (a << u) | (b << (v+1)))
              for a in (0, 1) for b in (0, 1)]
    for later in (0, 1):
        f = [(y >> (v+2)) & 1 for y in values]
        if sum(f) % 2:
            ia, ib = f[0] ^ f[1], f[0] ^ f[2]
            return later, ia, ib, f[0] ^ (ia & ib)
        values = [y ^ ((y << 1) | (y << 2)) for y in values]
    raise AssertionError("the mixed coefficient must change in one step")


def due(k, epoch=0):
    return 12*((1 << k) + 4*span(k)*epoch) + signs(k)[0]


def panel(k: int, operands, target: int = 0):
    """First two pins, then an arbitrary number of literal extension sites."""
    a, b, *extra = operands
    u, v, _, stock = wire(k)
    width = v+3+2*len(extra)
    bits = stock | (a << u) | (b << (v+1)) | (target << (v+2))
    for j, bit in enumerate(extra):
        bits |= bit << (v+3+2*j)
    return Row(f"{bits:0{width}b}", 1-width, right=EAST)


def vote(k, a, b, c, runs=2, backend="auto"):
    x = panel(k, [a, b], c)
    probes = [(t, t+x.start, 1) for t in (due(k, j) for j in range(runs))]
    engine, rows = sample(x, probes, backend)
    return engine, "".join(rows)


@lru_cache(maxsize=128)
def product_date(k: int, extra: int, epoch: int = 0):
    """Find a shared date by propagating only the mixed coefficients."""
    if extra < 0:
        raise ValueError("expected a nonnegative extension width")
    u, v, _, stock = wire(k)
    states = [stock | (a << u) | (b << (v+1))
              for a in (0, 1) for b in (0, 1)]
    bound = (1 << (v+3))-1
    lo = due(k, epoch)
    terms = 0
    for t in range(lo + extra + 1):
        base = sum(x >> (v+2) for x in states) % 2
        terms = (terms & ~1) | base
        if t >= lo and (terms >> extra) & 1:
            return t
        terms ^= (terms << 1) & ((1 << (extra+1))-1)
        feed = (1 << int(Q[t % 12])) - 1
        states = [(x ^ ((x << 1) | (x << 2) | feed)) & bound for x in states]
    raise AssertionError("each requested product must occur in its interval")


def product(k, extra, epoch=0, backend="auto"):
    """Exhaustive test only. The read date above needs no truth table."""
    from itertools import product as vectors
    t = product_date(k, extra, epoch)
    values = []
    for inputs in vectors((0, 1), repeat=extra+2):
        x = panel(k, inputs)
        engine, rows = sample(x, [(t, t+x.start, 1)], backend)
        values.append(int(rows[0]))
    return engine, sum(values) % 2


def adder(a, b, c, d):
    """Four independent bare inputs at rays 8, 9, 13 and 15."""
    bits = 0x40F2 | (a << 8) | (b << 9) | (c << 13) | (d << 15)
    return Row(f"{bits:017b}", -16, right=EAST)


def add(a, b, c, d, runs=1, backend="auto"):
    probes = []
    for i in range(runs):
        t = 3072*i + 56
        probes.extend((t, t-j, 1) for j in (13, 14, 15, 16))
        probes.append((t+1, t+1-16, 1))
    engine, rows = sample(adder(a, b, c, d), probes, backend)
    return engine, [tuple(map(int, rows[j:j+5])) for j in range(0, len(rows), 5)]


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("scale", type=int, nargs="?", default=2)
    p.add_argument("--backend", default="auto")
    p.add_argument("--runs", type=int, default=3)
    args = p.parse_args()
    k = args.scale
    if args.runs <= 0:
        p.error("expected a positive number of runs")
    u, v, sign, _ = wire(k)
    print(f"scale {k}  input ray {u}  target ray {v}  selector polarity {sign}")
    print(f"gate ticks {12 << k}  repeat ticks {12*span(k)}  east {EAST}")
    _, ia, ib, ic = signs(k)
    print(f"nonlinear gate at tick {due(k)}  input signs {ia}{ib}  target sign {ic}")
    for a in (0, 1):
        for b in (0, 1):
            _, values = chain(k, a, b, 5, args.backend)
            assert values == [(a+2*b+j) % 4 for j in range(5)]
            engine, taps = read(k, a, b, args.runs, args.backend)
            assert taps == f"{b}{b ^ a ^ sign}"*args.runs
            print(f"{engine}  inputs {a}{b}  encoded register {values}  bare gate {taps}")
            for c in (0, 1):
                _, bits = vote(k, a, b, c, args.runs, args.backend)
                assert bits == str(c ^ ic ^ ((a ^ ia) & (b ^ ib))) * args.runs
    _, full = product(k, 4, backend=args.backend)
    assert full
    print(f"six-input mixed coefficient at tick {product_date(k, 4)}  {full}")
    _, stages = add(1, 1, 1, 1, args.runs, args.backend)
    for lo, carry, neighbor, hi, end in stages:
        assert lo + 2*hi + 4*end == 5
    print(f"1+1+1+2  repeated stages (low, carry, neighbor, high, overflow)  {stages}")


if __name__ == "__main__":
    main()
