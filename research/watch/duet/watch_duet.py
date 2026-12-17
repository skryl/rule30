"""Compile every map of two live Rule 30 registers and replay the physical orbit."""

import argparse
from dataclasses import dataclass

from research.watch.far.watch_far import BLOCK, commands, pack
from research.watch.program.watch_program import STABLE, plan
from research.watch.relay.watch_relay import outward
from research.watch.store.watch_store import _back, apply, assemble, left_cone
from research.general.watched.watched import locked, number


WORDS = (0x480073757, 0x2B3397C353F, 0xFC80073757, 0x39B397C353F)
MASK = (1 << 42) - 1
GENERATORS = {"T": "1230", "S": "3102", "M": "1013"}
CARRY = "1302"


def compose(f, g):
    """Run f, then g. Digit i of the table gives the output on i."""
    return "".join(g[int(i)] for i in f)


def compiler():
    """Breadth-first search in the monoid of functions on four states."""
    queue = ["0123"]
    scripts = {"0123": ""}
    for f in queue:
        for op, g in GENERATORS.items():
            fg = compose(f, g)
            if fg not in scripts:
                queue.append(fg)
                scripts[fg] = scripts[f]+op
    assert len(scripts) == 256 and max(map(len, scripts.values())) == 8
    return scripts


SCRIPTS = compiler()


def encode(maps):
    if any(f not in SCRIPTS for f in maps):
        raise ValueError("each table needs four digits from 0 to 3")
    return "".join(SCRIPTS[f] for f in maps)


def aligned(maps):
    """Equivalent elementary tables with fixed absolute left phase."""
    return [GENERATORS[c] for c in encode(maps).replace("M", "MMMMM")]


def gates(low, high):
    """Low and high truth tables, each in order 00, 01, 10, 11."""
    if any(not 0 <= g < 16 for g in (low, high)):
        raise ValueError("expected two four-bit truth tables")
    return "".join(str((low >> j & 1) + 2*(high >> j & 1)) for j in range(4))


def predicate(mask):
    if not 0 <= mask < 16:
        raise ValueError("expected a four-bit acceptance mask")
    return "".join(str(mask >> j & 1) for j in range(4))


def data(i, extra=0, packed=False):
    if not 0 <= i < 4 or extra < 0:
        raise ValueError("expected state 0..3 and a nonnegative suffix")
    if packed:
        return WORDS[i] | extra << 42
    return 0x995 | (i & 1) << 1 | (i >> 1) << 24 | extra << 132


def bits(x, n):
    return outward(x, n)[::-1]


def crossing(d, suffix=b""):
    return outward(BLOCK, 12)*d, bytes((0, 1, 1))*(10*d)+suffix


# Each pair is (prefix inserted outward, pulse sequence in time order).
SEGMENTS = {
    "I": (crossing(5),),
    "T": (crossing(1),),
    "S": (crossing(4, bits(772269325926367, 50)), crossing(7)),
    "M": ((b"", bits(8690863988089, 44)), crossing(6)),
}


def segments(script):
    return tuple(s for op in script for s in SEGMENTS[op])


def measures(script):
    parts = segments(script)
    return sum(len(h) for h, _ in parts), sum(len(v) for _, v in parts)


@dataclass(frozen=True)
class Layout:
    origin: int
    elapsed: int
    blocks: int
    deadline: int
    extent: int

    @classmethod
    def make(cls, script, ops):
        assemble(ops)
        width, elapsed = measures(script)
        blocks = 2*((elapsed+2)//3)+2
        origin = width+12*blocks
        deadline = elapsed+30*blocks+30
        extent = origin+186*(elapsed//2)+155*(3*blocks+9+10*len(ops))
        return cls(origin, elapsed, blocks, deadline, extent)


def inverse(script, left):
    """Compile the initial controller from the requested final left half-row."""
    size = len(left)
    for head, pulses in reversed(segments(script)):
        left = (head + _back(left, pulses))[:size]
    return left


def rail(script, ops="", size=None):
    layout = Layout.make(script, ops)
    if size is None:
        size = layout.extent
    if size < 0:
        raise ValueError("negative rail size")
    left = left_cone(commands(layout.blocks-2, ops), size)
    left = (outward(BLOCK, 12)*layout.blocks + left)[:size]
    return inverse(script, left)


def patch(maps, ops="", *, initial=0, extra=0, packed=False):
    """First site and full finite patch. Extend left by WALL, right by zero."""
    x = data(initial, extra, packed)
    script = ("" if packed else "I")+encode(maps)
    layout = Layout.make(script, ops)
    return 1+layout.origin-layout.extent, rail(script, ops)[::-1]+bits(x, x.bit_length())


def integer(low_first):
    return int(low_first[::-1].translate(bytes.maketrans(b"\0\1", b"01")), 2)


def cyclic_rail(script, size):
    """Successive columns solving the simultaneous inverse strip equations."""
    if not script or size < 0:
        raise ValueError("need a nonempty script and nonnegative size")
    state = []
    for head, pulses in segments(script):
        state.append((integer(head) if head else 0, integer(pulses), 0, len(head)-1, len(pulses)-1))
    out = bytearray()
    for _ in range(size):
        shown = [(head if pos >= 0 else a) & 1 for head, a, _, pos, _ in state]
        out.append(shown[0])
        next_state = []
        for i, (head, a, b, pos, top) in enumerate(state):
            incoming = shown[(i+1) % len(state)]
            if pos >= 0:
                head = head >> 1 | (a & 1) << pos
            c = (a >> 1 | incoming << top) ^ (a | b)
            next_state.append((head, c, a, pos, top))
        state = next_state
    return bytes(out)


@dataclass(frozen=True)
class Visit:
    tick: int
    low: int
    high: int
    state: int


@dataclass(frozen=True)
class Trace:
    visits: tuple
    accumulator: tuple
    first: int | None
    stable: int | None


def replay(maps, ops="", *, initial=0, extra=0, packed=False, rounds=None, change=None):
    """Simulate the entire cone. For cycles, rounds bounds only the replay."""
    maps = tuple(maps)
    script = encode(maps)
    prefix = "" if packed else "I"
    x = data(initial, extra, packed)
    if rounds is None:
        layout = Layout.make(prefix+script, ops)
        origin = layout.origin
        margin = layout.deadline+100*len(ops)+65
        left = rail(prefix+script, ops, margin+origin+1)
        runs = 1
    else:
        if rounds < 1 or not script or ops:
            raise ValueError("use a positive round count, nontrivial cycle and no continuation")
        width, duration = measures(script)
        origin, preparation = measures(prefix)
        margin = preparation+rounds*(width+duration)+5
        left = inverse(prefix, cyclic_rail(script, margin+origin+1))
        runs = rounds
    if change is not None and (not 0 <= change < runs or not script.startswith("T")):
        raise ValueError("change needs an in-range visit to a program starting with T")
    row = integer(left[::-1]) | x << len(left)
    t = 0
    base = origin
    visits = []

    def run_op(op):
        nonlocal base, row, t
        for head, pulses in SEGMENTS[op]:
            base -= len(head)
            if head:
                assert (row >> (margin+base+1)) % (1 << len(head)) == integer(head[::-1])
            for bit in pulses:
                assert row >> (margin+base) & 1 == bit
                if rounds is None:
                    assert row >> margin & 3 != 2
                row = (row << 1) ^ (row | row >> 1)
                t += 1

    def register(i):
        assert row >> (margin+base+1) & MASK == WORDS[i]
        assert row >> (margin+base+4) & 1 == i & 1
        assert row >> (margin+base+36) & 1 == i >> 1
        return Visit(t, base+4, base+36, i)

    if not packed:
        assert row >> (margin+base+2) & 1 == initial & 1
        assert row >> (margin+base+25) & 1 == initial >> 1
        run_op("I")
    i = initial
    visits.append(register(i))
    for n in range(runs):
        altered = n == change
        if altered and i != 2:
            raise ValueError("change requires state 2 at the chosen round")
        for f in maps:
            for op in SCRIPTS[f]:
                if altered:
                    row ^= 1 << (margin+base+36)
                run_op(op)
                i = 1 if altered else int(GENERATORS[op][i])
                altered = False
                register(i)
            visits.append(register(i))
    if rounds is not None:
        return Trace(tuple(visits), (), None, None)
    assert t == layout.elapsed and base == 12*layout.blocks
    assert row >> (margin+1) == pack(layout.blocks, row >> (margin+base+1))
    q = i & 1
    accumulator = []
    expected = None
    final = plan(commands(layout.blocks-2, ops))
    for j in range(len(final)+1):
        if j < len(final):
            assert row >> margin & 1 == final[j]
        if layout.deadline <= t <= layout.deadline+100*len(ops) and (t-layout.deadline) % 100 == 0:
            w = row >> (margin+2)
            assert not row >> (margin+1) & 1 and locked(w) and w & 1 == q
            accumulator.append((t, q))
            index = (t-layout.deadline)//100
            token = ops[index] if index < len(ops) else "?"
            if token in "01":
                assert row >> (margin-5) & 1 == int(token)
            q = apply(token, q)
            if q is None:
                expected = t+1
        if row >> margin & 3 == 2:
            assert t == expected
            return Trace(tuple(visits), tuple(accumulator), t, None)
        if j == len(final):
            assert expected is None and (row >> (margin+1) & 8191) in STABLE
            return Trace(tuple(visits), tuple(accumulator), None, t)
        row = (row << 1) ^ (row | row >> 1)
        t += 1


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("maps", nargs="*", help="four digits per table, applied from left to right")
    p.add_argument("--gates", type=number, nargs=2, action="append", metavar=("LOW", "HIGH"),
                   help="append two simultaneous truth tables")
    p.add_argument("--aligned", action="store_true", help="fix absolute left phase")
    p.add_argument("--initial", type=int, default=2)
    p.add_argument("--extra", type=number, default=0)
    p.add_argument("--packed", action="store_true", help="start directly in the register form")
    p.add_argument("--ops", default="", help="stationary continuation in 01?-")
    p.add_argument("--accept", type=number, help="append the indicated four-bit acceptance mask")
    p.add_argument("--rounds", type=int, help="observe the given number of rounds of an infinite cycle")
    p.add_argument("--change", type=int, help="change the upper register at the start of this round")
    args = p.parse_args()
    maps = args.maps + [gates(g, h) for g, h in args.gates or ()]
    if not maps:
        maps = [CARRY]
    if args.accept is not None:
        maps.append(predicate(args.accept))
    if args.aligned:
        maps = aligned(maps)
    print("script", encode(maps))
    y = replay(maps, args.ops, initial=args.initial, extra=args.extra, packed=args.packed,
               rounds=args.rounds, change=args.change)
    for v in y.visits:
        print(f"tick {v.tick}, sites {v.low} and {v.high}, state {v.state}")
    for t, q in y.accumulator:
        print(f"tick {t}, site 2 holds {q}")
    if y.first is not None:
        print(f"first 01 at tick {y.first}")
    if y.stable is not None:
        print(f"permanent silence proved at tick {y.stable}")


if __name__ == "__main__":
    main()
