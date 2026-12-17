"""Compile nested deep reads and replay a single ordinary initial row."""

from typing import NamedTuple

from research.coupler.archive_alarm.coupler_archive_alarm import back, column_pair
from research.coupler.fresh.coupler_fresh import answer, pad, terminal
from research.moving_reel.march_cache.moving_reel_march_cache import KEEP, field
from research.moving_reel.march_triple.moving_reel_march_triple import PAIR, RECORD
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class Op(NamedTuple):
    width: int
    minimum: int
    mode: int
    pin: int
    add: int
    value: int


class Entry(NamedTuple):
    op: Op
    age: int
    other: int
    common: int
    delay: int


class Block(NamedTuple):
    prefix: str
    columns: tuple[int, int]
    ticks: int


def text(data):
    return "".join(map(str, data[::-1]))


def hold(width):
    return text(field([KEEP], max(13, width), loop=True)[:width])


def extend(block, west):
    """Pull a new western prefix back past a previous segment of the run."""
    if not block.ticks:
        return west
    early = back(*block.columns, "0"*(block.ticks-1)+west, block.ticks)
    return early[:len(west)]+block.prefix


def block(prefix, east, ticks, shift, backend):
    assert len(prefix) == ticks+shift
    row = Row(prefix+east, -len(prefix), "0", "0")
    windows = [(u, -shift-1, 2) for u in range(ticks)]
    windows.append((ticks, -shift, len(east)+len(prefix)))
    _, got = sample(row, windows, backend)
    return Block(prefix, column_pair(got[:-1]), ticks), got[-1]


def choose(east, op, backend):
    """Enumerate a growing interval until two ages agree to the given width."""
    k = op.minimum
    m = 1
    while True:
        width = 78*(k+m)
        row = Row(hold(width)+east, -width, "0", "0")
        windows = [(52*j, -26*j, max(1, op.width)) for j in range(k, k+m+1)]
        _, got = sample(row, windows, backend)
        seen = {}
        for j, v in enumerate(got, start=k):
            key = v[:op.width]
            if key in seen:
                return seen[key], j
            seen[key] = j
        m *= 2


def record(east, age, extra, backend):
    t, d = 52*age, 26*age
    row = Row(hold(t+d+extra+2)+east, -t-d-extra-2, "0", "0")
    windows = [(u, -d-1, 2) for u in range(t)]
    windows.append((t, -d, t+d+len(east)))
    windows += [(t+u, -d-2, 2) for u in range(extra)]
    _, got = sample(row, windows, backend)
    return got[t], got[t+1:], Block(hold(t+d), column_pair(got[:t]) if t else (0, 0), t)


def prepare(east, op, backend):
    if min(op.minimum, op.width) < 0 or set(op[2:]) - {0, 1}:
        raise ValueError("use nonnegative age and width and four binary controls")
    a, b = choose(east, op, backend)
    extra = max(128, op.width+2)
    while True:
        left, right = (record(east, m, extra, backend) for m in (a, b))
        t = next((i for i, (u, v) in enumerate(zip(left[1], right[1])) if u[1] != v[1]), None)
        if t is not None:
            break
        extra *= 2
    if int(left[1][t][1]) != op.value:
        left, right = right, left
        a, b = b, a
    common = next(i for i, (u, v) in
                  enumerate(zip(left[0].ljust(t, "0"), right[0].ljust(t, "0"))) if u != v)
    assert op.width <= common < t and left[1][:t] == right[1][:t]
    size = t+403
    tail = text(terminal(op.add, size)[:size-21])
    target = tail + f"{pad(op.mode, op.pin):020b}"[::-1]
    cut = (back(*column_pair(left[1][:t]), target, t)+left[1][0])[-size:]
    trials = []
    for age, r in ((a, left), (b, right)):
        trial, data = block(extend(r[2], cut), east, 52*age+t+241, 26*age+162, backend)
        trials.append((trial, data))
    assert trials[0][1][:50] != trials[1][1][:50]
    return Entry(op, a, b, common, t), *trials[0]


def compile_stream(data, ops, backend="auto"):
    if len(data) != 3 or set(data) - {0, 1}:
        raise ValueError("supply three input bits")
    a, b, c = data
    seed = f"{0xdfe92dd284a | (a << 26) | (b << 29) | (c << 32):050b}"[::-1]
    start, east = block(hold(195), seed, 130, 65, backend)
    entries, blocks = [], [start]
    for op in ops:
        entry, part, east = prepare(east, op, backend)
        entries.append(entry)
        blocks.append(part)
    west = ""
    for part in reversed(blocks):
        west = extend(part, west)
    return Row(west+seed, -len(west), "0", "0"), entries


def replay(row, entries, data, backend="auto"):
    ticks, shift = 130, 65
    windows, expect = [], []

    def stored():
        a, b, c = data
        windows.append((ticks, -shift, 50))
        expect.append(RECORD[a+2*b+4*c])

    stored()
    for item in entries:
        op = item.op
        for _ in range(item.age):
            ticks += 52
            shift += 26
            stored()
        ticks += item.delay
        raw = op.value
        a, b = answer(op.mode, op.pin, raw)
        windows.extend([(ticks, -shift-21, 21), (ticks+78, -shift-60, 24)])
        expect.extend([pad(op.mode, op.pin)+(raw << 20), PAIR[2*a+b]])
        data = op.add, 1-b, 1-a
        ticks += 241
        shift += 162
        stored()
    used, seen = sample(row, windows, backend)
    assert [int(v[::-1], 2) for v in seen] == expect
    return used, ticks, shift, data
