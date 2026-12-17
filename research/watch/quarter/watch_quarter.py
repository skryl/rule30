"""Trace a moving two-bit register through additions, gate selection and NAND."""

import argparse

from research.watch.far.watch_far import Trace, cone, move, pack
from research.watch.program.watch_program import STABLE, plan
from research.watch.store.watch_store import apply, assemble
from research.general.watched.watched import locked, number, tick

WORDS = (0x90E24073757, 0x140C57C353F, 0xB5450073757, 0x1045997C353F)
MASK = (1 << 45) - 1
ADDRESSES = (7, 24, 9, 26)
ROUTES = (
    (0, 0, 2, 6, 1, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (0, 4, 1, 3, 1, 0, 0, 1, 0, 0, 1, 0, 5, 5, 3, 3, 3, 3, 3, 3, 3),
    (0, 4, 1, 5, 1, 0, 0, 5, 2, 3, 4, 3, 1, 0, 3, 3, 3, 3, 3),
    (0, 4, 17, 3, 0, 1, 0, 1, 3, 1, 4, 0, 0, 0, 3, 0, 5, 3),
    (6, 1, 0, 1, 3, 14, 1, 0, 2, 1, 11, 3, 3, 3),
    (0, 4, 1, 1, 1, 0, 1, 3, 2, 1, 0, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (0, 4, 14, 1, 0, 1, 1, 0, 1, 1, 0, 2, 3, 2, 8, 5, 3),
    (0, 4, 3, 0, 3, 1, 0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 5, 0, 4, 3, 3, 3, 3, 3),
    (0, 4, 3, 0, 3, 1, 0, 4, 8, 1, 0, 0, 1, 0, 3, 3, 3, 3, 3, 3),
    (0, 9, 3, 0, 1, 4, 1, 2, 11, 1, 2, 0, 0, 3, 3, 3, 3),
    (0, 7, 3, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
    (0, 8, 1, 6, 0, 0, 5, 1, 4, 2, 1, 2, 1, 0, 1, 3, 3, 3, 3),
    (0, 4, 3, 2, 0, 3, 1, 0, 4, 3, 1, 4, 1, 2, 1, 0, 1, 3, 3, 3, 3),
    (0, 4, 3, 6, 11, 3, 2, 1, 4, 3, 3, 3, 3, 3),
    (0, 9, 3, 0, 10, 1, 2, 5, 6, 3, 5, 3, 3),
    (22, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3),
)


def load(a, b, extra=0):
    """The only operand sites are payload offsets 1 and 18."""
    if a not in (0, 1) or b not in (0, 1) or extra < 0:
        raise ValueError("expected two bits and a nonnegative suffix")
    return 0x1E71D966AF4341D5 | a << 1 | b << 18 | extra << 117


def commands(g, r, ops):
    if not 0 <= g < 16 or r < 0:
        raise ValueError("expected a four-bit gate and a nonnegative count")
    return (2,) * (10*(r+4) - 1) + (3,) + ROUTES[g] + assemble(ops)


def value(a, b, j):
    """The binary value after j additions."""
    return ((1 - a) + 2*int(a == b) + j) % 4


def replay(g, a, b, d, r, ops="", *, extra=0, change=None):
    """Compare right and left counts, run the gate and continue on equality."""
    if d < 0:
        raise ValueError("negative right count")
    if change is not None and (r != d or not 0 <= change <= d - 5):
        raise ValueError("the diagnostic needs equal counts and five crossings after the change")
    cs = commands(g, r, ops)
    pulses = plan(cs)
    start = 30*r + 184
    assert len(pulses) == start + 100*len(ops) + 60
    payload = load(a, b, extra)
    x = pack(d + 4, payload)
    expected = None if d == r else (30*d + 120 if d < r else 30*r + 121)
    flip = None
    if change is not None:
        address = ADDRESSES[value(a, b, change)]
        flip = (120 + 30*change, 1 + 12*(d - change) + address)
    data = g >> (value(a, b, d) ^ (2 if flip else 0)) & 1
    visits, accumulator = [], []
    for t, row in enumerate(cone(x, len(pulses), left=cs, flip=flip)):
        if flip and t == flip[0]:
            x ^= 1 << (flip[1] - 1)
            payload ^= 1 << address
        assert row >> 6 == x
        if t <= start - 64 and t % 30 == 0:
            j = t//30 - 4
            n = d - j
            assert x == pack(n, payload)
            if j >= 0 and (not flip or j < change or j >= change + 5):
                p = value(a, b, j) ^ (2 if flip and j >= change + 5 else 0)
                assert payload & MASK == WORDS[p]
                assert payload >> 3 & 1 == p & 1 and payload >> 28 & 1 == p >> 1
            visits.append((t, n, payload))
            if n and t < start - 64:
                payload = move(payload)
        if start <= t <= start + 100*len(ops) and (t - start) % 100 == 0:
            assert locked(x >> 1) and x >> 1 & 1 == data
            i = (t - start)//100
            accumulator.append((t, data))
            token = ops[i] if i < len(ops) else "?"
            if token in "01":
                assert row & 1 == int(token)
            data = apply(token, data)
            if data is None:
                expected = t + 1
        if row >> 5 & 3 == 2:
            assert expected == t
            return Trace(t, None, tuple(visits), tuple(accumulator))
        if t == len(pulses):
            assert expected is None and x & 8191 in STABLE
            return Trace(None, t, tuple(visits), tuple(accumulator))
        assert row >> 5 & 1 == pulses[t]
        x = tick(pulses[t], x)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("d", type=int, nargs="?", default=8, help="right count")
    p.add_argument("r", type=int, nargs="?", help="left count, default same as d")
    p.add_argument("--gate", type=number, nargs=3, default=(12, 1, 1), metavar=("G", "A", "B"))
    p.add_argument("--extra", type=number, default=0)
    p.add_argument("--ops", default="", help="accumulator program after the gate")
    p.add_argument("--change", type=int, help="diagnostic flip after this many additions")
    args = p.parse_args()
    r = args.d if args.r is None else args.r
    out = replay(*args.gate, args.d, r, args.ops, extra=args.extra, change=args.change)
    for t, n, y in out.visits:
        if t < 120:
            continue
        if y & MASK in WORDS:
            digits = f"sites {4+12*n} and {29+12*n} hold {y>>3&1} and {y>>28&1}"
        else:
            digits = "the changed word is settling"
        print(f"tick {t}, blocks remaining {n}, {digits}")
    for t, v in out.accumulator:
        print(f"tick {t}, accumulator {v} at site 2")
    if out.first is not None:
        print(f"first 01 at tick {out.first}")
    else:
        print(f"permanent silence proved at tick {out.stable}")


if __name__ == "__main__":
    main()
