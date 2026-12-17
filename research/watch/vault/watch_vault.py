"""A side cell feeds the moving pair and receives the complemented AND."""

import argparse
from dataclasses import dataclass

from research.watch.duet.watch_duet import (GENERATORS, Layout, MASK, WORDS, bits, crossing, encode, integer,
                        segments)
from research.watch.far.watch_far import BLOCK, commands, pack
from research.watch.program.watch_program import STABLE, plan
from research.watch.relay.watch_relay import outward
from research.watch.store.watch_store import _back, apply, assemble, left_cone
from research.general.watched.watched import locked, number


ZERO = 0x2FB2EFA90FC80073757
LOW = 0xF5E9366EB3397C353F
CODE = 15370989546879
TURN = crossing(1)
PROMPT = (b"", bits(CODE, 44))
SELECT = (PROMPT, crossing(6))
SAVE = (PROMPT, crossing(11))


def data(bit, extra=0):
    if bit not in (0, 1) or extra < 0:
        raise ValueError("need an input bit and a nonnegative extra word")
    return ZERO | bit << 46 | extra << 74


def increments(delay, arg):
    if delay < 0 or arg not in (0, 1):
        raise ValueError("each command needs a nonnegative delay and a bit")
    return 8*delay+2*(1-arg)


def program(cmds):
    return tuple(part for d, b in cmds for part in
                 (TURN,)*increments(d, b)+SELECT+(TURN,)*5+SAVE)


def layout(cmds, maps=(), ops=""):
    assemble(ops)
    parts = program(cmds)+SELECT+segments("ST"+encode(maps))
    w = sum(len(h) for h, _ in parts)
    t = sum(len(p) for _, p in parts)
    d = 2*((t+2)//3)+2
    origin = w+12*d
    extent = origin+186*(t//2)+155*(3*d+9+10*len(ops))
    return Layout(origin, t, d, t+30*d+30, extent), parts


def inverse(parts, left):
    n = len(left)
    for head, pulses in reversed(parts):
        left = (head+_back(left, pulses))[:n]
    return left


def rail(cmds, maps=(), ops="", size=None):
    info, parts = layout(cmds, maps, ops)
    if size is None:
        size = info.extent
    if size < 0:
        raise ValueError("negative rail size")
    left = left_cone(commands(info.blocks-2, ops), size)
    return inverse(parts, (outward(BLOCK, 12)*info.blocks+left)[:size])


def patch(cmds, maps=(), ops="", *, initial=0, extra=0):
    """First site and patch bytes. Extend with WALL outward to the left and zeros right."""
    info, _ = layout(cmds, maps, ops)
    x = data(initial, extra)
    return 1+info.origin-info.extent, rail(cmds, maps, ops)[::-1]+bits(x, x.bit_length())


def cyclic_rail(cmds, size):
    if not cmds or size < 0:
        raise ValueError("use a nonempty cycle and nonnegative size")
    cols = [(integer(h) if h else 0, integer(p), 0, len(h)-1, len(p)-1)
            for h, p in program(cmds)]
    out = bytearray()
    for _ in range(size):
        shown = [(h if j >= 0 else a) & 1 for h, a, _, j, _ in cols]
        out.append(shown[0])
        after = []
        for i, (head, a, b, j, top) in enumerate(cols):
            if j >= 0:
                head = head >> 1 | (a & 1) << j
            incoming = shown[(i+1) % len(cols)]
            nxt = (a >> 1 | incoming << top) ^ (a | b)
            after.append((head, nxt, a, j, top))
        cols = after
    return bytes(out)


@dataclass(frozen=True)
class Cell:
    tick: int
    site: int
    bit: int

    def __str__(self):
        return f"{self.tick}/{self.site}/{self.bit}"


@dataclass(frozen=True)
class Visit:
    before: Cell
    argument: Cell
    product: Cell
    restored: Cell
    after: Cell


@dataclass(frozen=True)
class Trace:
    visits: tuple
    accumulator: tuple
    first: int | None
    stable: int | None
    edit: Cell | None


def replay(cmds, maps=(), ops="", *, initial=0, extra=0, rounds=None, change=None,
           and_change=None, switch=None):
    """Simulate the physical cone and check every read. Changes are diagnostic only."""
    cmds = tuple(cmds)
    x = data(initial, extra)
    if rounds is not None:
        if not cmds or rounds <= 0 or maps or ops:
            raise ValueError("cyclic replays need a nonempty program and no continuation")
        margin = rounds*sum(len(h)+len(p) for h, p in program(cmds))+5
        base = 0
        left = cyclic_rail(cmds, margin+1)
        cmds *= rounds
    else:
        info, _ = layout(cmds, maps, ops)
        margin = info.deadline+100*len(ops)+65
        base = info.origin
        left = rail(cmds, maps, ops, margin+base+1)
    edits = [i for i in (change, and_change, switch) if i is not None]
    if len(edits) > 1 or any(not 0 <= j < len(cmds) for j in edits):
        raise ValueError("at most one edit at an in-range instruction")
    row = integer(left[::-1]) | x << len(left)
    t = 0
    visits = []
    edit = None

    def cell(j):
        return Cell(t, base+j, row >> (margin+base+j) & 1)

    def flip(j):
        nonlocal row, edit
        row ^= 1 << (margin+base+j)
        edit = cell(j)

    def part(section):
        nonlocal row, t, base
        head, pulses = section
        base -= len(head)
        if head:
            assert row >> (margin+base+1) & ((1 << len(head))-1) == integer(head[::-1])
        for pulse in pulses:
            assert row >> (margin+base) & 1 == pulse
            if rounds is None:
                assert row >> margin & 3 != 2
            row = row << 1 ^ (row | row >> 1)
            t += 1

    def pair(i):
        assert row >> (margin+base+1) & MASK == WORDS[i]
        assert cell(4).bit+2*cell(36).bit == i

    pair(2)
    h = initial
    for j, (d, b) in enumerate(cmds):
        assert cell(47).bit == h
        if j == change:
            if row >> (margin+base+1) & ((1 << 74)-1) != ZERO:
                raise ValueError("stored-bit comparison needs the ordinary zero pattern")
            flip(47)
            h ^= 1
        old = cell(47)
        for k in range(increments(d, b)):
            part(TURN)
            pair((3+k) % 4)
        operand = cell(36)
        assert operand.bit == b
        for s in SELECT:
            part(s)
        z = h & b
        pair(2*z)
        if j == and_change:
            if not z:
                raise ValueError("the AND diagnostic needs a positive result")
            flip(36)
            z = 0
        product = cell(36)
        for k in range(5):
            part(TURN)
            pair((2*z+1+k) % 4)
        shown = cell(36)
        assert shown.bit == z
        if j == switch:
            if row >> (margin+base+1) & ((1 << 72)-1) != LOW:
                raise ValueError("the switch requires the ordinary low view")
            flip(51)
        for s in SAVE:
            part(s)
        h = 1-z if j != switch else 0
        pair(2)
        assert cell(47).bit == h
        visits.append(Visit(old, operand, product, shown, cell(47)))
    if rounds is not None:
        return Trace(tuple(visits), (), None, None, edit)

    for s in SELECT:
        part(s)
    i = 2*h
    pair(i)
    for op in "ST"+encode(maps):
        for s in segments(op):
            part(s)
        i = int(GENERATORS[op][i])
        pair(i)
    assert t == info.elapsed and base == 12*info.blocks
    assert row >> (margin+1) == pack(info.blocks, row >> (margin+base+1))
    q, expected = i & 1, None
    accumulator = []
    final = plan(commands(info.blocks-2, ops))
    for j in range(len(final)+1):
        if j < len(final):
            assert row >> margin & 1 == final[j]
        delta = t-info.deadline
        if 0 <= delta <= 100*len(ops) and delta % 100 == 0:
            w = row >> (margin+2)
            assert not row >> (margin+1) & 1 and locked(w) and w & 1 == q
            accumulator.append((t, q))
            q = apply((ops+"?")[delta//100], q)
            if q is None:
                expected = t+1
        if row >> margin & 3 == 2:
            assert t == expected
            return Trace(tuple(visits), tuple(accumulator), t, None, edit)
        if j == len(final):
            assert expected is None and (row >> (margin+1) & 8191) in STABLE
            return Trace(tuple(visits), tuple(accumulator), None, t, edit)
        row = row << 1 ^ (row | row >> 1)
        t += 1


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("commands", nargs="+", metavar="DELAY,BIT")
    p.add_argument("--initial", type=int, default=0)
    p.add_argument("--extra", type=number, default=0)
    p.add_argument("--rounds", type=int)
    p.add_argument("--map", action="append", default=[])
    p.add_argument("--ops", default="")
    choices = p.add_mutually_exclusive_group()
    choices.add_argument("--change", type=int)
    choices.add_argument("--and-change", type=int)
    choices.add_argument("--switch", type=int)
    args = p.parse_args()
    cmds = [tuple(map(int, x.split(","))) for x in args.commands]
    y = replay(cmds, args.map, args.ops, initial=args.initial, extra=args.extra,
               rounds=args.rounds, change=args.change, and_change=args.and_change,
               switch=args.switch)
    print("tick/site/value    stored    argument    AND    restored    stored again")
    for v in y.visits:
        print(v.before, v.argument, v.product, v.restored, v.after)
    if y.edit is not None:
        print(f"one diagnostic edit at {y.edit}")
    for t, b in y.accumulator:
        print(f"tick {t}, site 2 holds {b}")
    if y.first is not None:
        print(f"first 01 at tick {y.first}")
    if y.stable is not None:
        print(f"permanent silence proved at tick {y.stable}")


if __name__ == "__main__":
    main()
