"""Run a train of Rule 30 countdowns feeding a stationary 01 detector."""

import argparse
from dataclasses import dataclass

from research.watch.far import watch_far as twelve
from research.watch.fifteen import watch_fifteen as fifteen
from research.watch.program.watch_program import STABLE, plan
from research.watch.store.watch_store import _back, apply, assemble, left_cone
from research.general.watched.watched import locked, number


def pulses(d):
    return bytes(fifteen.CLOCK) * (4*d) + plan(fifteen.RECEIVE)


def outward(x, width):
    return bytes((x >> j) & 1 for j in range(width-1, -1, -1))


@dataclass(frozen=True)
class Layout:
    origin: int
    elapsed: int
    blocks: int
    receiver: int
    deadline: int
    extent: int

    @classmethod
    def for_program(cls, stages, ops, prime_depth):
        if any(d < 5 or m not in (0, 1) for d, m in stages):
            raise ValueError("use depth at least five and one command bit per stage")
        if prime_depth is not None and prime_depth < 7:
            raise ValueError("use at least seven initial blocks for a literal AND")
        assemble(ops)
        elapsed = sum(36*d+30 for d, _ in stages)
        if prime_depth is not None:
            elapsed += 36*prime_depth+30
        blocks = 2*((elapsed+2)//3)+2
        receiver = 12*blocks+1
        origin = receiver + sum(15*d+5 for d, _ in stages)
        deadline = elapsed+30*blocks+30
        extent = origin+31*(elapsed//2)+155*(3*blocks+9+10*len(ops))
        return cls(origin, elapsed, blocks, receiver, deadline, extent)


def aligned_prime(stages):
    """Pick a literal AND depth between seven and eleven for fixed absolute phase."""
    elapsed = sum(36*d+30 for d, _ in stages)
    return 7+(3+3*(elapsed//2)) % 5


def rail(stages, ops="", *, prime_depth=None, size=None):
    """Site origin first, then leftward. The rail is independent of input data."""
    layout = Layout.for_program(stages, ops, prime_depth)
    if size is None:
        size = layout.extent
    if size < 0:
        raise ValueError("negative rail size")
    left = left_cone(twelve.commands(layout.blocks-2, ops), size)
    block = outward(twelve.BLOCK, 12)
    left = (bytes((1,)) + block*layout.blocks + left)[:size]
    block = outward(fifteen.BLOCK, 15)
    for d, m in reversed(stages):
        head = bytes((1-m, 0, 0, 0, 0)) + block*d
        left = (head + _back(left, pulses(d)))[:size]
    if prime_depth is not None:
        left = _back(left, pulses(prime_depth))
    return left


def data(value, extra):
    if isinstance(value, tuple):
        d, a, b = value
        return d, fifteen.pack(d, fifteen.operand(a, b, extra)), a & b
    if value not in (0, 1) or extra < 0:
        raise ValueError("expected an initial bit and a nonnegative suffix")
    return None, ((53 if value else 82) + (extra << 12)) << 1, value


def patch(stages, ops="", *, value=1, extra=0):
    """Exact finite patch. Extend on the left by watch_program.WALL, right by zero."""
    d, x, _ = data(value, extra)
    layout = Layout.for_program(stages, ops, d)
    left = rail(stages, ops, prime_depth=d)
    return 1+layout.origin-layout.extent, left[::-1] + outward(x, max(1, x.bit_length()))[::-1]


def cone(stages, ops, prime_depth, layout, raw, flip):
    margin = layout.deadline+100*len(ops)+60+5
    left = rail(stages, ops, prime_depth=prime_depth, size=margin+layout.origin+1)
    y = int(left.translate(bytes.maketrans(b"\0\1", b"01")), 2) | raw << len(left)
    for t in range(margin-4):
        if flip and t == flip[0]:
            y ^= 1 << (margin+flip[1])
        yield y >> (margin-5)
        y = (y << 1) ^ (y | (y >> 1))


@dataclass(frozen=True)
class Visit:
    tick: int
    site: int
    old: int
    command: int
    depth: int
    remaining: int
    new: int


@dataclass(frozen=True)
class Trace:
    first: int | None
    stable: int | None
    visits: tuple
    accumulator: tuple


def replay(stages, ops="", *, value=1, extra=0, change=None):
    """Check every tick on the physical cone. value is a bit or (depth, a, b)."""
    stages = tuple(stages)
    prime, raw, q = data(value, extra)
    layout = Layout.for_program(stages, ops, prime)
    t0 = 36*prime+30 if prime is not None else 0
    x = layout.origin
    flip = None
    if change is not None:
        if not 0 <= change < len(stages):
            raise ValueError("invalid stage index")
        earlier = stages[:change]
        if not stages[change][1]:
            raise ValueError("the diagnostic needs a true command")
        flip = (t0+sum(36*d+30 for d, _ in earlier), x+2-sum(15*d+5 for d, _ in earlier))
    visits, accumulator = [], []
    expected = None
    commands = plan(twelve.commands(layout.blocks-2, ops))
    for t, row in enumerate(cone(stages, ops, prime, layout, raw, flip)):
        if prime is not None:
            if t == 27:
                assert row >> (5+x+15*prime-7) & 1 == q
            if t == 36*prime:
                k = fifteen.count(row >> (6+x))
                assert k == 0 if q else k >= (3*prime-2)//7
        if t == t0:
            w = row >> (7+x)
            if flip and t == flip[0]:
                if q != 1:
                    raise ValueError("the diagnostic needs a live one")
                w ^= 1
            assert not row >> (6+x) & 1 and locked(w) and w & 1 == q
        if len(visits) < len(stages) and t >= t0:
            d, m = stages[len(visits)]
            y = x-15*d-5
            changed = change == len(visits)
            if t == t0:
                assert row >> (5+x) & 1 == 1-m
                old = row >> (7+x) & 1
                assert old == q ^ changed
            if t == t0+36*d:
                z = row >> (6+y)
                remaining = fifteen.count(z)
                q = 1 - (old & m)
                assert remaining == 0 if q else remaining >= 2
                if changed:
                    assert z % (1 << 20) == 0xE1BCC
                else:
                    assert z >> 2 & 1 == old & m and z >> 4 & 1 == q
                visits.append(Visit(t0, x+2, old, m, d, remaining, q))
                t0 = t+30
                x = y
        if t == layout.elapsed:
            assert x == layout.receiver
            w = row >> (7+x)
            receiver = twelve.pack(layout.blocks, 1+4*w)
            assert row >> 6 == receiver and locked(w) and w & 1 == q
        if t >= layout.elapsed:
            if layout.deadline <= t <= layout.deadline+100*len(ops) and (t-layout.deadline) % 100 == 0:
                w = row >> 7
                assert not row >> 6 & 1 and locked(w) and w & 1 == q
                accumulator.append((t, q))
                i = (t-layout.deadline)//100
                op = ops[i] if i < len(ops) else "?"
                if op in "01":
                    assert row & 1 == int(op)
                q = apply(op, q)
                if q is None:
                    expected = t+1
            if t < layout.elapsed+len(commands):
                assert row >> 5 & 1 == commands[t-layout.elapsed]
        if row >> 5 & 3 == 2:
            assert expected == t
            return Trace(t, None, tuple(visits), tuple(accumulator))
    assert expected is None and row >> 6 & 8191 in STABLE
    return Trace(None, t, tuple(visits), tuple(accumulator))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stages", nargs="*", metavar="DEPTH,BIT", help="e.g. 5,1 7,0 8,1")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--bit", type=int, default=1)
    group.add_argument("--and", dest="prime", type=int, nargs=3, metavar=("DEPTH", "A", "B"))
    parser.add_argument("--ops", default="", help="stationary continuation in 01?-")
    parser.add_argument("--change", type=int, help="flip the incoming one of a true command")
    parser.add_argument("--extra", type=number, default=0)
    args = parser.parse_args()
    stages = [tuple(map(int, s.split(","))) for s in args.stages]
    value = tuple(args.prime) if args.prime is not None else args.bit
    trace = replay(stages, args.ops, value=value, extra=args.extra, change=args.change)
    for v in trace.visits:
        print(f"tick {v.tick}, site {v.site}, NAND {v.old} {v.command}, "
              f"{v.remaining} of {v.depth} blocks at {v.tick+36*v.depth}, result {v.new} at {v.tick+36*v.depth+30}")
    for t, q in trace.accumulator:
        print(f"tick {t}, accumulator {q} at site 2")
    if trace.first is not None:
        print(f"first 01 at tick {trace.first}")
    else:
        print(f"permanent silence proved at tick {trace.stable}")


if __name__ == "__main__":
    main()
