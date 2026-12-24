"""Compare two unbounded addresses and apply a Toffoli update to the selected record."""

from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def layout(a, b, left, right):
    if min(a, b) < 0 or len(left) != 3 or len(right) != 3:
        raise ValueError("expected two nonnegative counts and triples")
    if any(pin not in (0, 1) for pin in (*left, *right)):
        raise ValueError("binary data pins required")
    start = -38-32*max(a, b)
    row = ["0"]*(-start)
    row[-10-start:] = "1100100001"
    p, e, r = left
    q, f, u = right
    i = -26-32*a-start
    j = -38-32*b-start
    row[i:i+6] = f"{1-r}{e}{1-p}011"
    row[j:j+6] = f"{u}{1-f}{1-q}011"
    return Row("".join(row), start)


def decode(bits):
    z, c, d, k = map(int, bits)
    branch = 1-k
    p = d ^ branch
    e = c if branch else 1 ^ c ^ p
    return branch, p, e, z


def replay(a, b, left, right, backend="auto"):
    row = layout(a, b, left, right)
    u, v = 16*a+9, 16*b+15
    t = min(u, v)
    i = -2-t
    windows = [(j, -3-j, 1) for j in range(t)]
    windows += [(t, i-1, 3), (t+1, i-1, 1), (t+2, i-2, 4),
                (t+3, i-3, 4), (t+4, i-2, 4), (max(u, v)+4, -4-max(u, v), 4)]
    engine, trace = sample(row, windows, backend)
    if any(bit != "0" for bit in trace[:t]):
        raise AssertionError(("early encounter", a, b))
    head, clear, load, middle, final, late = trace[t:]
    s = int(b < a)
    p, e, r = right if s else left
    expected = f"{r ^ (1-e)}{1-e}{p}1" if s else f"{1-r}{p ^ e}{1-p}1"
    if (head, clear, load, middle) != (f"1{s}1", "0", f"{p}0{1-s}1", expected):
        raise AssertionError(("gates", a, b, left, right, head, clear, load, middle))
    answer = decode(final)
    if answer != (s, p, e, r ^ (p & e)):
        raise AssertionError(("Toffoli", a, b, left, right, final))
    first, second = (late, final) if s else (final, late)
    return engine, t, first, second


def verify(a, b, backend="auto"):
    triples = tuple(product((0, 1), repeat=3))
    pins = tuple(product(triples, repeat=2))
    rows = [layout(a, b, *values) for values in pins]
    # Each four-site sample at T+4 has cone [-8-2T,3]. Four trailing
    # zeros therefore isolate neighbouring tests in one native replay.
    stride = len(rows[0].data)+4
    row = Row("".join(r.data+"0000" for r in rows), rows[0].start)
    t, late = sorted((16*a+9, 16*b+15))
    assert -8-2*late >= row.start
    windows = [(i+4, k*stride-4-i, 4) for i in (t, late) for k in range(len(rows))]
    engine, trace = sample(row, windows, backend)
    first, second = trace[:len(rows)], trace[len(rows):]
    reports = set(zip(first, second, strict=True))
    for (left, right), bits in zip(pins, first, strict=True):
        p, e, r = left if a <= b else right
        if decode(bits) != (int(b < a), p, e, r ^ (p & e)):
            raise AssertionError(("selected operation", left, right, bits))
    if len(reports) != 64:
        raise AssertionError(("two-sample collision", a, b))
    return engine, t, len(reports)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int, nargs="?", default=58)
    parser.add_argument("b", type=int, nargs="?", default=52)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, event, total = verify(args.a, args.b, args.backend)
    print(f"{name}  A={args.a}  B={args.b}  event={event}  distinct reports={total}")
