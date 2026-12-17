"""A computed AND changes the speed of a Rule 30 counter."""

import argparse
from dataclasses import dataclass

from research.watch.program.watch_program import STABLE, plan
from research.watch.store.watch_store import apply, assemble, left_cone
from research.general.watched.watched import locked, number, tick

WALL = "000110011111111"
BLOCK = 16332
CLOCK = (0, 1, 1, 0, 1, 1, 1, 0, 0)
RECEIVE = (6, 1, 2, 0, 0, 1, 5, 3, 3)
SLOW = 0x16937898
FAST = 0xC46B0


def pack(d, x):
    if d < 0 or x < 0:
        raise ValueError("negative depth or payload")
    return (x << (15*d)) | (BLOCK * ((1 << (15*d)) - 1) // 32767)


def count(x):
    if x < 0:
        raise ValueError("negative word")
    d = 0
    while x & 32767 == BLOCK:
        x >>= 15
        d += 1
    return d


def operand(a, b, extra=0):
    if a not in (0, 1) or b not in (0, 1) or extra < 0:
        raise ValueError("expected two bits and a nonnegative suffix")
    return 1 | a << 1 | b << 2 | extra << 256


def commands(d, ops):
    if d < 7:
        raise ValueError("use at least seven blocks for the receiver")
    return (2, 3, 0, 0) * (4*d) + RECEIVE + assemble(ops)


def cone(x, duration, left, flip):
    """Full Rule 30 cone. The least significant output bit is site −5."""
    width = duration + 5
    if left is None:
        bits = "".join(WALL[-i % 15] for i in range(width + 1))
    else:
        bits = left_cone(left, width + 1).translate(bytes.maketrans(b"\0\1", b"01"))
    row = int(bits, 2) | x << (width + 1)
    for t in range(duration + 1):
        if flip and t == flip[0]:
            row ^= 1 << (width + flip[1])
        yield row >> (width - 5)
        row = (row << 1) ^ (row | row >> 1)


def mark(phase):
    return int(phase == 0 or phase >= 8)


def control(x):
    q = x & 1
    a = x >> 13 & 1
    b = x >> 18 & 1
    flip = a & (1-b)
    return q, a, b, q ^ flip, 63 + 18*((q ^ flip) - q)


def crossing(x, delay):
    """Advance a payload by one observed crossing, with a block prepended."""
    y = pack(1, x)
    for t in range(delay):
        c = CLOCK[t % 9]
        assert c or not y & 1
        y = tick(c, y)
    return y


def report_time(a, b, d):
    if d < 4:
        raise ValueError("use at least four blocks")
    if a and b:
        return 36*d + 8
    phase = (10+d-4) % 11
    return 252 + 63*(d-4) - 11*(1-mark(phase))


@dataclass(frozen=True)
class Trace:
    first: int | None
    stable: int | None
    control_bit: int
    visits: tuple
    count_at_receiver: int | None
    accumulator: tuple


def replay(a, b, d, ops="", *, extra=0, autonomous=False, change=False, last=False):
    """Check every tick until a report or entry into the silent invariant."""
    x = pack(d, operand(a, b, extra))
    q = a & b
    flip = None
    if autonomous:
        if change or ops:
            raise ValueError("use the receiver to change the AND or apply instructions")
        duration = report_time(a, b, d)
        cs = None
        if last:
            if q or d < 13 or (d-13) % 11:
                raise ValueError("last needs a zero AND and depth 13+11n")
            flip = (duration-81, 29)
            duration -= 11
        pulses = CLOCK * (duration//9 + 1)
        expected = duration
    else:
        if last:
            raise ValueError("last needs the autonomous controller")
        cs = commands(d, ops)
        pulses = plan(cs)
        duration = len(pulses)
        assert duration == 36*d + 90 + 100*len(ops)
        if change:
            flip = (27, 15*d-7)
            q ^= 1
        expected = None
    visits, accumulator = [], []
    remaining = None
    next_visit = (144 if q else 252) if autonomous else None
    k = d-4
    previous = None
    for t, row in enumerate(cone(x, duration, cs, flip)):
        if flip and flip[0] == t:
            x ^= 1 << (flip[1]-1)
        assert row >> 6 == x
        if t == 27:
            assert (x >> (15*d-8)) & 1 == q
        if t == next_visit:
            payload = x >> (15*k)
            assert count(x) == k
            if previous is not None:
                assert payload == previous
            if q:
                assert payload & ((1 << 20)-1) == FAST
                visits.append((t, k, None, None, None, None, 36))
                delay = 36
            else:
                phase = (10+d-4-k) % 11
                u, v, w, out, delay = control(payload)
                assert u == (0 if last and k == 0 else mark(phase))
                if not last or k:
                    assert out == mark((phase+1) % 11) or (last and k == 1)
                visits.append((t, k, u, v, w, out, delay))
            if k:
                previous = crossing(payload, delay)
                if last and k == 2:
                    previous ^= 1 << 13
                k -= 1
                next_visit += delay
            else:
                next_visit = None
        cut = 36*d
        if not autonomous and t == cut:
            remaining = count(x)
            assert remaining == 0 if q else remaining >= (3*d-2)//7
        if not autonomous and cut+30 <= t <= cut+30+100*len(ops) and (t-cut-30) % 100 == 0:
            assert not x & 1 and locked(x >> 1) and x >> 1 & 1 == q
            index = (t-cut-30)//100
            accumulator.append((t, q))
            token = ops[index] if index < len(ops) else "?"
            if token in "01":
                assert row & 1 == int(token)
            q = apply(token, q)
            if q is None:
                expected = t+1
        if row >> 5 & 3 == 2:
            assert expected == t
            return Trace(t, None, (a & b) ^ change, tuple(visits), remaining, tuple(accumulator))
        if t == duration:
            assert not autonomous and expected is None and x & 8191 in STABLE
            return Trace(None, t, (a & b) ^ change, tuple(visits), remaining, tuple(accumulator))
        assert row >> 5 & 1 == pulses[t]
        x = tick(pulses[t], x)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("d", type=int, nargs="?", default=13, help="number of fifteen-cell blocks")
    p.add_argument("--bits", type=int, nargs=2, default=(0, 1), metavar=("A", "B"))
    p.add_argument("--extra", type=number, default=0)
    p.add_argument("--ops", default="")
    p.add_argument("--autonomous", action="store_true", help="period-fifteen wall without a receiver")
    p.add_argument("--change", action="store_true", help="toggle the computed AND at tick 27")
    p.add_argument("--last", action="store_true", help="toggle site 29 on the last slow visit")
    args = p.parse_args()
    trace = replay(*args.bits, args.d, args.ops, extra=args.extra, autonomous=args.autonomous,
                   change=args.change, last=args.last)
    print(f"tick 27, site {15*args.d-7} holds {trace.control_bit}")
    for t, k, q, a, b, out, delay in trace.visits:
        msg = f"tick {t}, count {k}"
        if k:
            if q is not None:
                msg += f", marker {q}, controls {a}{b}, next marker {out}"
            msg += f", next visit after {delay} ticks"
        print(msg)
    if trace.count_at_receiver is not None:
        print(f"tick {36*args.d}, count {trace.count_at_receiver}")
    for t, value in trace.accumulator:
        print(f"tick {t}, accumulator {value} at site 2")
    if trace.first is not None:
        print(f"first 01 at tick {trace.first}")
    else:
        print(f"permanent silence proved at tick {trace.stable}")


if __name__ == "__main__":
    main()
