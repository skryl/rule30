"""A single moving marker chooses a count decrement and a later data source."""

import argparse

from research.watch.far.watch_far import BLOCK, Trace, cone, pack
from research.watch.program.watch_program import STABLE, plan
from research.watch.store.watch_store import apply, assemble
from research.general.watched.watched import locked, number, tick

WORDS = (
    (0x492C3B6729E, 0x65F81E64D5E, 0x5A2C3B6729E, 0x51F81E64D5E),
    (0x40480073757, 0x6B3397C353F, 0xFC80073757, 0x79B397C353F),
)
OTHER = (0x42C3B6729E, 0x7781E64D5E)
ROUTE = (9, 5, 12, 1, 4, 15, 5, 2, 4, 1, 0, 1, 3, 3, 3, 3)


def load(a, b, c, extra=0):
    if any(x not in (0, 1) for x in (a, b, c)) or extra < 0:
        raise ValueError("expected three input bits and a nonnegative suffix")
    return 32254866 | a | b << 2 | c << 15 | extra << 187


def commands(r, ops):
    if r < 0:
        raise ValueError("negative count")
    return (2,) * (10*(r + 8) - 1) + (3,) + ROUTE + assemble(ops)


def pair(b, c, j):
    p = (3 - b - 2*c + j) % 4
    return p & 1, p >> 1


def count(x):
    k = 0
    while x & 4095 == BLOCK:
        x >>= 12
        k += 1
    return k


def crossing(payload):
    """One 30-tick crossing for either timing of the register."""
    y = pack(1, payload)
    for j in range(30):
        assert j % 3 or not y & 1
        y = tick(int(j % 3 != 0), y)
    return y


def replay(a, b, c, d, r, ops="", *, extra=0, change=None, autonomous=False):
    """Check the entire physical right half-line against the pulse model."""
    if d < 0 or r < 0:
        raise ValueError("negative count")
    if change is not None and (not a or d != r or not 0 <= change <= d-6 or autonomous):
        raise ValueError("use a=1, equal counts and at least six crossings after the change")
    x0 = load(a, b, c, extra)
    x = pack(d + 8, x0)
    flip = None
    if change is not None:
        flip = (240 + 30*change, 1 + 12*(d - change))
    if autonomous:
        if ops:
            raise ValueError("the autonomous countdown takes no instructions")
        cs = None
        r = d + 1
        expected = 30*d + 240 + 3*(1-a)
        pulses = bytes((0, 1, 1)) * (expected//3)
    else:
        cs = commands(r, ops)
        pulses = plan(cs)
        assert len(pulses) == 30*r + 388 + 100*len(ops)
        expected = None if d == r else (30*d + 240 + 3*(1-a) if d < r else 30*r + 241)
    start = 30*r + 328
    u, v = pair(b, c, d)
    data = v if a and not flip else u
    visits, accumulator = [], []
    payload = x0
    for t, row in enumerate(cone(x, len(pulses), left=cs, flip=flip)):
        if flip and t == flip[0]:
            x ^= 1 << (flip[1] - 1)
            payload ^= 1
        assert row >> 6 == x
        if t <= 30*(min(d, r) + 8) and t % 30 == 0:
            j = t//30 - 8
            k = d - j
            assert x == pack(k, payload)
            if j >= 0:
                u, v = pair(b, c, j)
                assert count(x) == k
                marker = payload & 1
                if not flip or j < change:
                    assert payload % (1 << 43) == WORDS[a][u + 2*v]
                    assert payload >> 22 & 1 == u
                    assert payload >> (35 if a else 40) & 1 == v
                    assert payload >> 35 & 1 == (v if a else u)
                elif j >= change + 6:
                    assert payload % (1 << 39) == OTHER[u]
                visits.append((t, k, payload))
            if k and j < r:
                payload = crossing(payload)
        if 243 <= t < 30*(min(d, r) + 8) and t % 30 == 3:
            assert count(x) == k - marker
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
    p.add_argument("r", type=int, nargs="?", help="left count, default equal to d")
    p.add_argument("--bits", type=int, nargs=3, default=(1, 1, 0), metavar=("A", "B", "C"))
    p.add_argument("--extra", type=number, default=0)
    p.add_argument("--ops", default="")
    p.add_argument("--change", type=int, help="switch the marker after this many additions")
    p.add_argument("--autonomous", action="store_true", help="period-12 countdown without a release")
    args = p.parse_args()
    r = args.d if args.r is None else args.r
    result = replay(*args.bits, args.d, r, args.ops, extra=args.extra,
                    change=args.change, autonomous=args.autonomous)
    for t, k, x in result.visits:
        msg = f"tick {t}, count {k}, marker {x & 1} at {1+12*k}"
        if k and t < 30*min(args.d, r) + 240:
            msg += f", count after three ticks {k - (x & 1)}"
        print(msg)
    for t, v in result.accumulator:
        print(f"tick {t}, accumulator {v} at site 2")
    if result.first is not None:
        print(f"first 01 at tick {result.first}")
    else:
        print(f"permanent silence proved at tick {result.stable}")


if __name__ == "__main__":
    main()
