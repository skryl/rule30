"""Literal four-bit records select between two payloads on a blank background."""

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def layout(a, b, p, q):
    if min(a, b) < 0 or any(pin not in (0, 1) for pin in (p, q)):
        raise ValueError("expected nonnegative counts and binary payloads")
    start = -20-8*max(a, b)
    data = ["0"]*(-start)
    data[-10-start:] = "1100100001"
    for at, bit in ((-13-8*a, p), (-17-8*b, 1-q)):
        data[at-3-start:at+1-start] = f"{bit}011"
    return Row("".join(data), start)


def replay(a, b, p, q, backend="auto"):
    row = layout(a, b, p, q)
    u, v = 4*a+5, 4*b+7
    t = min(u, v)
    i = -2-t
    windows = [(j, -4-j, 4) for j in range(t)]
    windows += [(t, i-4, 6), (t+1, i-1, 1), (t+2, i-2, 4), (t+3, i-1, 1)]
    # Repeat the output observation at the more distant record.
    windows.append((max(u, v)+3, -3-max(u, v), 1))
    engine, trace = sample(row, windows, backend)
    for j, bits in enumerate(trace[:t]):
        if bits != f"{j % 2}0{(j//2) % 2}1":
            raise AssertionError(("early contact", j, bits))
    record, clear, dock, result, later = trace[t:]
    selected = p if a <= b else 1-q
    if record != f"{selected}111{int(b < a)}1" or clear != "0":
        raise AssertionError(("record", a, b, record, clear))
    if dock != f"{1-selected}0{int(a <= b)}1":
        raise AssertionError(("reload", a, b, dock))
    if int(result) != (p if a <= b else q):
        raise AssertionError(("selection", a, b, result))
    return engine, t, int(result), int(later)


if __name__ == "__main__":
    import argparse
    from itertools import product

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int, nargs="?", default=513)
    parser.add_argument("b", type=int, nargs="?", default=512)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    for p, q in product((0, 1), repeat=2):
        name, tick, value, late = replay(args.a, args.b, p, q, args.backend)
        print(f"{name}  A={args.a}  B={args.b}  pq={p}{q}  tick={tick}  first={value}  later={late}")
