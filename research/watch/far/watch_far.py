"""Watch Rule 30 count down, compare two lengths and load a distant gate."""

import argparse
from dataclasses import dataclass

from research.watch.program.watch_program import STABLE, plan
from research.watch.store.watch_store import apply, assemble, left_cone
from research.general.watched.watched import locked, number, tick

WALL = "000010011111"
BLOCK = 1992
PATTERN = (5975, 5439)
LAYOUT = (9, 45, 1085, 2179, 15, 7, 221, 191, 139, 7307, 61, 1163, 1215, 1095, 195, 1)
RELEASE = (3, 0, 0, 4, 3, 5, 3, 3, 3)


def pack(depth, x):
    if depth < 0 or x < 0:
        raise ValueError("negative depth or payload")
    return (x << (12*depth)) | (BLOCK * ((1 << (12*depth)) - 1) // 4095)


def load(g, a, b, extra=0):
    if not 0 <= g < 16 or a not in (0, 1) or b not in (0, 1) or extra < 0:
        raise ValueError("expected a four-bit gate, two bits and a nonnegative suffix")
    return LAYOUT[g] | a << 8 | b << 9 | extra << 49


def move(x):
    """One crossing. The low bit of the right word is at site 1."""
    if x < 0 or not x & 1:
        raise ValueError("expected an odd positive payload")
    y = pack(1, x)
    for t in range(30):
        assert t % 3 or not y & 1
        y = tick(int(t % 3 != 0), y)
    assert y & 1 and y.bit_length() == x.bit_length() + 42
    if x & 8191 in PATTERN:
        assert y & 8191 == PATTERN[1 - (x >> 3 & 1)]
    return y


def cone(raw, ticks, *, left=None, flip=None):
    """Full-cone Rule 30 evolution from site -5 through the right edge."""
    margin = ticks + 5
    if left is None:
        bits = "".join(WALL[-i % 12] for i in range(margin + 1))
    else:
        bits = left_cone(left, margin + 1).translate(bytes.maketrans(b"\0\1", b"01"))
    row = int(bits, 2) | (raw << (margin + 1))
    for t in range(ticks + 1):
        if flip and t == flip[0]:
            row ^= 1 << (margin + flip[1])
        yield row >> (margin - 5)
        row = (row << 1) ^ (row | (row >> 1))


def countdown(depth, x):
    """The twelve-cell wall needs no program or preassigned end time."""
    if x < 0 or not x & 1:
        raise ValueError("expected an odd positive payload")
    states = []
    for t, row in enumerate(cone(pack(depth, x), 30*depth)):
        if t % 30 == 0:
            d = depth - t//30
            assert row >> 6 == pack(d, x)
            if t == 30:
                gate = int(bool(x & 192))
            if t == 60:
                assert x & 8191 == PATTERN[gate]
            states.append((t, d, x))
            if d:
                x = move(x)
        assert ((row >> 5) & 3 == 2) == (t == 30*depth)
    return states


def commands(r, ops):
    """r is the left count. The two additional crossings form the gate."""
    if r < 0:
        raise ValueError("negative count")
    return (2,) * (10*(r+2) - 1) + RELEASE + assemble(ops)


@dataclass(frozen=True)
class Trace:
    first: int | None
    stable: int | None
    visits: tuple
    accumulator: tuple


def replay(g, a, b, d, r, ops="", *, extra=0, change=None):
    """Run a gate at right count d against the independent left count r."""
    if d < 0:
        raise ValueError("negative right count")
    if change is not None and (r != d or not 0 <= change < d):
        raise ValueError("the diagnostic needs equal counts and 0 <= change < d")
    cs = commands(r, ops)
    pulses = plan(cs)
    start = 30*r + 90
    assert len(pulses) == start + 100*len(ops) + 60
    payload = load(g, a, b, extra)
    x = pack(d + 2, payload)
    q = (g >> (a + 2*b)) & 1
    expected = None if d == r else (30*d + 60 if d < r else 30*r + 61)
    flip = None if change is None else (60 + 30*change, 4 + 12*(d - change))
    data = q ^ (d & 1) ^ int(change is not None)
    visits, accumulator = [], []
    for t, row in enumerate(cone(x, len(pulses), left=cs, flip=flip)):
        if flip and t == flip[0]:
            x ^= 1 << (flip[1] - 1)
            payload ^= 8
        assert row >> 6 == x
        if t <= start - 30 and t % 30 == 0:
            n = d + 2 - t//30
            assert x == pack(n, payload)
            if t == 30:
                assert int(bool(payload & 192)) == q
            if t >= 60:
                bit = q ^ ((t//30) & 1) ^ int(flip is not None and t >= flip[0])
                assert payload >> 3 & 1 == bit
                if not flip or t != flip[0]:
                    assert payload & 8191 == PATTERN[bit]
            visits.append((t, n, payload))
            if n and t < start - 30:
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
            assert expected is None and (x & 8191) in STABLE
            return Trace(None, t, tuple(visits), tuple(accumulator))
        assert row >> 5 & 1 == pulses[t]
        x = tick(pulses[t], x)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("d", type=int, nargs="?", default=8, help="right count")
    p.add_argument("r", type=int, nargs="?", help="left count, default same as d")
    p.add_argument("--gate", type=number, nargs=3, default=(6, 1, 0), metavar=("G", "A", "B"))
    p.add_argument("--extra", type=number, default=0, help="arbitrary high bits beyond the gate")
    p.add_argument("--ops", default="", help="accumulator program after equal arrival")
    p.add_argument("--change", type=int, help="diagnostic flip after this many carried crossings")
    p.add_argument("--countdown", type=number, metavar="X", help="period-12 countdown of d blocks with odd payload X")
    args = p.parse_args()
    if args.countdown is not None:
        states = countdown(args.d, args.countdown)
        print(f"{len(states)-1} crossings, first 01 at tick {states[-1][0]}")
        return
    r = args.d if args.r is None else args.r
    out = replay(*args.gate, args.d, r, args.ops, extra=args.extra, change=args.change)
    for t, n, v in out.visits:
        carried = f", carried bit {v >> 3 & 1} at site {4 + 12*n}" if t >= 60 else ""
        print(f"tick {t}, blocks remaining {n}{carried}")
    for t, v in out.accumulator:
        print(f"tick {t}, accumulator {v} at site 2")
    if out.first is not None:
        print(f"first 01 at tick {out.first}")
    else:
        print(f"permanent silence proved at tick {out.stable}")


if __name__ == "__main__":
    main()
