"""Read a physical sample into the next Duo and Triple records."""

from typing import NamedTuple

from research.coupler.archive_alarm.coupler_archive_alarm import back, column_pair, source, span
from research.moving_reel.march_cache.moving_reel_march_cache import field
from research.moving_reel.march_duo.moving_reel_march_duo import EMIT, FIRST, KEEP, PAIR, layer, prepend
from research.moving_reel.march_pack.moving_reel_march_pack import push, scan
from research.moving_reel.march_triple.moving_reel_march_triple import RECORD, install
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def pad(c, d):
    return (0x7e820 + 1024*d) if c else (0x61908 + 512*d)


def answer(c, d, b):
    return b ^ (c & d), d ^ c


def terminal(e, width):
    west = field([KEEP], width, loop=True)
    data = scan(*push(e), prepend([KEEP]*4, west))
    return prepend([KEEP]*5, data)


def replay(gate, a, b, c, d, v, backend="auto", *, delay=0, flip=False, east=""):
    """Read a masked command on one ordinary orbit or test one change."""
    if {a, b, c, d, v} - {0, 1} or delay < 0 or gate not in range(16):
        raise ValueError("use binary operands, a truth table and nonnegative delay")
    t, x = 622+52*delay, -303-26*delay
    width = t+78-x+39
    select = (0x20421c0, 0x1b9, 0x1f39c3f) if v else FIRST
    west = field([KEEP]*3, width)
    west = scan(6, 20, pad(c, d), 0xe3ef2000 ^ (0x124*v), west)
    west = prepend([FIRST, EMIT[12]]+[KEEP]*5+[select], west)
    west = layer(gate, delay, west)
    tape = "".join(map(str, west[:width][::-1])) + f"{PAIR[2*a+b]:024b}"[::-1]
    row = Row(tape+east, -width, "0", "0")
    windows = [(t, x, 21), (t+78, x-39, 24)]
    used, bits = sample(row, windows, backend, flip=(t, x+20) if flip else None)
    raw = (gate >> (2*a+b) & 1) ^ v
    assert int(bits[0][::-1], 2) == pad(c, d) + (raw << 20)
    r, s = answer(c, d, raw ^ int(flip))
    assert int(bits[1][::-1], 2) == PAIR[2*r+s]
    return used, raw, (r, s)


class Write(NamedTuple):
    rows: tuple[Row, Row]
    ages: tuple[int, int]
    depth: int
    delay: int
    bits: tuple[int, int]
    controls: tuple[int, int, int]
    holds: int


def compile_pair(data, r, s, c, d, e, holds, backend="auto"):
    """Assemble the common reader and the two original single-row cones."""
    if not 0 <= r < s or holds < 0 or {c, d, e} - {0, 1}:
        raise ValueError("choose increasing ages, a nonnegative hold and three bits")
    extra = 128
    while True:
        p, q = (source(data, n, extra, backend) for n in (r, s))
        t = next((j for j, (u, v) in enumerate(zip(p[2], q[2])) if u[1] != v[1]), None)
        if t is not None:
            break
        extra *= 2
    depth = next(j for j, (u, v) in enumerate(zip(p[1], q[1])) if u != v)
    assert t > depth and p[2][:t] == q[2][:t]
    width = span(s)+t+241+162+78*holds
    tail = "".join(map(str, terminal(e, width)[:width-21][::-1]))
    target = tail+f"{pad(c, d):020b}"[::-1]
    west = back(*column_pair(p[2][:t]), target, t) + p[2][0]
    rows = []
    for age, record in ((r, p), (s, q)):
        n = span(age)
        before = back(*record[0], west[-width:], n) + str(record[0][0] & 1)
        field_row = install(*data, age)
        known = "".join(str(field_row[j]) for j in range(-n//2, 50))
        rows.append(Row(before[-width:]+known, -width, "0", "0"))
    return Write(tuple(rows), (r, s), depth, t, (int(p[2][t][1]), int(q[2][t][1])),
                 (c, d, e), holds)


def store(w, backend="auto", *, flip=False):
    """Check every sample, both operands and the new Triple throughout the wait."""
    c, d, e = w.controls
    traces, saved = [], []
    for age, bit, row in zip(w.ages, w.bits, w.rows):
        n = span(age)
        t = n+w.delay
        windows = [(n, -16, 16+w.depth+1)]
        windows += [(u, -1, 1) for u in range(n, t)]
        windows += [(t, -21, 21), (t+78, -60, 24)]
        windows += [(t+241+52*i, -162-26*i, 50) for i in range(w.holds+1)]
        used, seen = sample(row, windows, backend, flip=(t, -1) if flip else None)
        traces.append(seen[:w.delay+1])
        raw, duo, *records = (int(v[::-1], 2) for v in seen[w.delay+1:])
        assert raw == pad(c, d) + (bit << 20)
        a, b = answer(c, d, bit ^ int(flip))
        assert duo == PAIR[2*a+b]
        assert records == [RECORD[e+2*(1-b)+4*(1-a)]]*(w.holds+1)
        saved.append((e, 1-b, 1-a))
    p, q = traces
    assert p[0][:-1] == q[0][:-1] and p[0][-1] != q[0][-1]
    assert p[1:] == q[1:]
    return used, tuple(saved)
