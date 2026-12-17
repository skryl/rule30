"""Watch a Rule 30 pair select a lane, keep it changing, then test and transfer."""
import argparse
from dataclasses import dataclass

from research.watch.dual.watch_dual import setup
from research.watch.program.watch_program import STABLE, hold, plan
from research.watch.store.watch_store import PACKETS, apply, assemble, left_cone
from research.general.watched.watched import cone, locked, number, tick

TEMPLATE = 0x10609
DEEP = frozenset((
    13618, 21042, 79154, 86578, 152114, 210226, 217650, 283186,
    341298, 348722, 472370, 479794, 537906, 545330, 603442, 610866,
    676402, 734514, 741938, 774706, 807474, 865586, 873010, 996658,
    1004082, 1036850,
))
ROUTER = PACKETS["-"] + (
    12, 13, 7, 8, 11, 9, 7, 8, 10, 13, 11, 11,
    13, 8, 8, 10, 7, 5, 11, 6, 3, 6, 5, 6,
) + (3,) * 17
SENSE = (5, 3, 1, 3, 5, 3)
TRANSFER = SENSE + (3,) * 6
POLLS = (
    (1,), (1, 0), (4,), (5, 3, 1, 5, 3, 1, 3, 0),
    (5, 3, 1, 3, 1, 5), (3, 5, 3, 1, 3, 5, 3),
    (5, 3, 1, 1, 4, 1, 1, 3, 3, 0), (5, 5, 7, 5, 0),
    (5, 5, 7, 6), (5, 3, 1, 1, 4, 1, 1, 3, 4),
    SENSE, (5, 3, 1, 1, 4, 5, 0), (5, 5, 3), (3, 0), (0,), (7, 0),
)


def seed(a, b, extra=0):
    """A and B initially occupy sites 14 and 16. Extra starts at site 62."""
    if a not in (0, 1) or b not in (0, 1) or extra < 0:
        raise ValueError("expected two bits and a nonnegative suffix")
    return TEMPLATE | (a << 12) | (b << 14) | (extra << 60)


def lanes(word):
    """Return sites 3, 7 and 8 in that order."""
    return (word >> 1 & 1, word >> 5 & 1, word >> 6 & 1)


def route(m, q):
    return m | q, m, (1 - m) | q


def tagged(word):
    """Read the invariant at a command boundary."""
    if locked(word):
        return 0, word & 1
    if (word << 1) % (1 << 20) in DEEP:
        return 1, 1 - (word >> 7 & 1)
    raise ValueError("outside both invariant sets")


def steady(a, b, pairs, extra=0, flip=None):
    """Observe the infinite period-seven execution for the requested display time."""
    if pairs < 0 or (flip is not None and (a or b or not 0 <= flip < pairs)):
        raise ValueError("a flip needs input 00 and a displayed pair")
    edit = None if flip is None else (41 + 8 * flip, 8)
    w = seed(a, b, extra)
    snapshots = []
    for t, (detector, word) in enumerate(cone(w, 40 + 8*pairs, edit)):
        assert detector != 2
        if t >= 41 and t % 4 == 1:
            n = (t - 41) // 8
            q = a ^ b ^ int(flip is not None and n >= flip)
            value = q ^ int(t % 8 == 1)
            assert lanes(word) == route(1 - a, value)
            snapshots.append((t, *lanes(word)))
        if t >= 40 and t % 8 == 0:
            q = a ^ b ^ int(flip is not None and t > edit[0])
            assert tagged(word) == (1 - a, q)
            assert word.bit_length() == w.bit_length() + t
    return snapshots


def commands(a, b, pairs, ops="", *, gate=None, computed=False):
    """The first decoder is optional. The final probe follows the store program."""
    if pairs < 0 or (gate is not None and not 0 <= gate < 16):
        raise ValueError("expected nonnegative pairs and a four-bit gate")
    prefix = setup(a, b) + ROUTER if computed else hold(10)
    if gate is None:
        dispatch = TRANSFER
    else:
        poll = POLLS[gate]
        length = sum(c + 1 for c in poll)
        dispatch = poll + (95 - length, 3)
    return prefix + hold(2 * pairs) + dispatch + assemble(ops)


@dataclass(frozen=True)
class Trace:
    first: int | None
    stable: int | None
    lanes: tuple
    writes: tuple


def replay(a, b, pairs, ops="", extra=0, *, gate=None, computed=False, flip=False):
    """Compare a physical cone with the pulse and bank models at every tick."""
    w = seed(a, b, extra)
    if computed:
        w = extra
    if flip and (a or b or computed or pairs < 1 or gate is not None):
        raise ValueError("the diagnostic uses the short 00 transfer with at least one pair")
    controls = commands(a, b, pairs, ops, gate=gate, computed=computed)
    pulses = plan(controls)
    base = 6000 if computed else 40
    release = base + 8 * pairs
    m, q = 1 - a, a ^ b ^ int(flip)
    if gate is None:
        first = release + 26 if q else None
        resume = release + 50
        reg = m
    else:
        fires = (gate >> (q + 2*m)) & 1
        first = release + sum(c + 1 for c in POLLS[gate]) if fires else None
        resume = release + 100
        reg = 0
    events = {}
    if first is None:
        for j, op in enumerate(ops + "?"):
            t = resume + 100*j
            events[t] = reg, op
            reg = apply(op, reg)
            if reg is None:
                first = t + 1
                break
    end = len(pulses) if first is None else first
    margin = end + 5
    left = left_cone(controls, margin + 1)
    row = int(left.translate(bytes.maketrans(b"\0\1", b"01")), 2)
    row |= w << (margin + 2)
    x = w << 1
    snapshots, writes = [], []
    for t in range(end + 1):
        if flip and t == 41:
            row ^= 1 << (margin + 8)
            x ^= 1 << 7
        pulse = pulses[t] if t < len(pulses) else 0
        assert row >> margin == ((x << 1) | pulse)
        word = x >> 1
        if computed and t == 5600:
            assert (word & 1, word >> 8 & 1) == (q, m)
        if base <= t <= release and (t - base) % 8 == 0:
            assert tagged(word) == (m, a ^ b if t == base else q)
        if base < t < release and (t - base) % 4 == 1:
            value = q ^ int((t - base) % 8 == 1)
            assert lanes(word) == route(m, value)
            snapshots.append((t, *lanes(word)))
        if t in events:
            value, op = events[t]
            assert locked(word) and word & 1 == value
            if op in "01":
                assert row >> (margin - 5) & 1 == int(op)
            writes.append((t, value, op))
        if row >> margin & 3 == 2:
            assert t == first
            return Trace(t, None, tuple(snapshots), tuple(writes))
        if t == len(pulses):
            assert first is None and (x & 8191) in STABLE
            return Trace(None, t, tuple(snapshots), tuple(writes))
        row = (row << 1) ^ (row | (row >> 1))
        x = tick(pulse, x)
    raise AssertionError("missing expected report")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("a", type=int)
    parser.add_argument("b", type=int)
    parser.add_argument("--pairs", type=int, default=5)
    parser.add_argument("--ops", default="")
    parser.add_argument("--extra", type=number, default=0)
    parser.add_argument("--gate", type=number)
    parser.add_argument("--computed", action="store_true")
    parser.add_argument("--steady", action="store_true")
    parser.add_argument("--flip", action="store_true")
    args = parser.parse_args()
    if args.steady:
        if args.computed or args.gate is not None or args.ops:
            parser.error("steady mode runs ordinary passes forever")
        samples = steady(args.a, args.b, args.pairs, args.extra, 0 if args.flip else None)
        result = None
    else:
        result = replay(args.a, args.b, args.pairs, args.ops, args.extra,
                        gate=args.gate, computed=args.computed, flip=args.flip)
        samples = result.lanes
    print("tick | site 3 | select at 7 | site 8")
    for t, low, sel, high in samples:
        print(f"{t:4d} | {low:6d} | {sel:11d} | {high:6d}")
    if result is None:
        print("Period-seven controller. The selected lane toggles indefinitely.")
        return
    for t, v, op in result.writes:
        print(f"Tick {t}, register {v}, instruction {op}")
    if result.first is not None:
        print("First 01 at tick", result.first)
    else:
        print("Permanent silence proved at tick", result.stable)


if __name__ == "__main__":
    main()
