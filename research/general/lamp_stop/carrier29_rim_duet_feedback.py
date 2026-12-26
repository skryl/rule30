"""Computed thresholds seed the next charged program on a single Rule 30 row.

Each block is a threshold, 1 or 2, and a string of instructions.
A literal 'b' writes (!state) AND b. A '+' adds the current state to
the new count. Each count determines the next physical threshold.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.lamp_stop import carrier29_rim_duet_bridge as bridge
from research.general.lamp_stop import carrier29_rim_duet_route as route
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

q, dock = bridge.q, bridge.dock


class Block(NamedTuple):
    threshold: int
    ops: str

    def mode(self):
        if self.threshold not in (1, 2) or set(self.ops)-set("01+"):
            raise ValueError("expected a threshold of 1 or 2 and operations from 0, 1, +")
        return 2-self.threshold


class Output(NamedTuple):
    engine: str
    counts: tuple
    markers: tuple
    test: tuple
    date: int | None
    hits: tuple


def dimensions(size, blocks):
    """Nominal clock and ray at final dock contact, before neutral padding."""
    n, t = 2+715*size, 6+488*size
    for b in blocks:
        d, k = b.mode(), b.ops.count("+")
        n += (1-d)*715+9927+481*k+763*(len(b.ops)-k)+199
        t += (1-d)*488+q.base(d)+156+344*k+573*(len(b.ops)-k)+144
    return n+9717, t+q.base(1)+8


def pads(n, t):
    a = 2*(n+1794+5-(t+6) % 5) % 5
    x = t+488*a-(n+715*a+10)-dock.port(t+488*a)
    return a+5*((-3*(x//5)) % 7)


def _insert(payload, blocks, alarm):
    for b in reversed(blocks):
        payload = bridge._undo(payload, 1, 144, alarm)+q.pair.field(q.pair.RELEASE, 0)
        for c in reversed(b.ops):
            if c == "+":
                payload = bridge._undo(payload, 4, 344, alarm)+q.pair.field(q.pair.USE, 0)
            else:
                payload = bridge._undo(payload, 7, 573, alarm)+q.pair.field(route.GATE[int(c)], 0)
        payload = bridge._undo(payload, 26, bridge.LEAD, alarm)+bridge.PLATE
        payload = bridge._sensor(payload, b.mode(), alarm)
        if b.threshold == 2:
            payload = bridge._undo(payload, 5, 488, alarm)+q.counter.slot(1, 0)
    return payload


def toggle(b, repeats, backend="auto"):
    """Only a finite prefix of the same infinite stock enters the probes."""
    if b not in (0, 1) or repeats < 1:
        raise ValueError("expected one bit and a positive number of visits")
    src = q.counter.board("1"+str(b))
    program = (Block(2, "1+01+"),)*repeats
    payload = _insert("", program, False)
    payload = bridge._undo(payload, 33, 982, False)
    assert len(payload) == 14092*repeats
    x = Row(payload+src.data, -1-len(payload), "0", src.right)
    windows = []
    for j in range(repeats):
        windows.append((8458+10175*j, -1986-3917*j, 1))
        windows.append((9179+10175*j, -2227-3917*j, 1))
    assert min(site-t for t, site, _ in windows) >= x.start
    engine, raw = sample(x, windows, backend)
    high = "".join(raw[::2])
    if raw[::2] != raw[1::2] or high != "".join(str(b ^ (i & 1)) for i in range(repeats)):
        raise AssertionError(raw)
    return engine, high


def board(bits, blocks, *, alarm=False):
    n, t = dimensions(len(binary(bits)), blocks)
    r = pads(n, t)
    n, t = n+715*r, t+488*r
    shift = n+10+dock.port(t)-t
    assert 0 <= r <= 34 and shift % 35 == 0
    src = q.counter.board(bits+"0"*r)
    payload = dock.terminal(t).data if alarm else ""
    payload = bridge._sensor(payload, 1, alarm)
    payload = _insert(payload, blocks, alarm)
    payload = bridge._undo(payload, 23+5*(len(bits)+r), 6+488*(len(bits)+r), alarm)
    start = src.start-len(payload)+shift
    if alarm:
        assert start == dock.limit(t)
    return Row(payload+src.data, start, "01" if alarm else "0", src.right)


def observe(bits, blocks, *, alarm=False, backend="auto"):
    """Schedule all candidate times using only program shapes."""
    blocks = tuple(blocks)
    x = board(bits, blocks, alarm=alarm)
    end, contact = dimensions(len(bits), blocks)
    r = pads(end, contact)
    end, contact = end+715*r, contact+488*r
    shift = end+10+dock.port(contact)-contact
    t, n = 6+488*(len(bits)+r), 2+715*(len(bits)+r)
    bound = len(bits)
    windows, high, scans, probes = set(), [], [], []

    def scan(limit, marked):
        starts = []
        for i in range(limit+1):
            tick = t+29*i
            keys = [(u, u+1-n+shift, 2) for u in range(tick, tick+(17 if marked else 4))]
            windows.update(keys)
            starts.append(keys)
        return starts

    for b in blocks:
        scans.append(scan(bound, False))
        d = b.mode()
        t += (1-d)*488+q.base(d)+8
        n += (1-d)*715+9717
        high.append((t, t-n-10+shift, 1))
        windows.add(high[-1])
        t, n, bound = t+148, n+210, 0
        group = [scan(0, True)]
        for op in b.ops:
            if op == "+":
                t, n, bound = t+344, n+481, bound+1
            else:
                t, n = t+573, n+763
            group.append(scan(bound, True))
        probes.append(group)
        t, n = t+144, n+199
    scans.append(scan(bound, False))
    assert (n+9717, t+q.base(1)+8) == (end, contact)
    high.append((contact, contact-end-10+shift, 1))
    windows.add(high[-1])
    date = dock.date(contact) if alarm else None
    hits = [(tick, dock.SITE, len(dock.MARKER)) for tick in range(date-1, date+2)] if alarm else []
    windows.update(hits)
    windows = sorted(windows)
    engine, samples = sample(x, windows, backend)
    raw = dict(zip(windows, samples, strict=True))

    def read(choices, marked):
        for i, keys in enumerate(choices):
            if raw[keys[0]] == "00":
                continue
            code = "".join("2" if raw[key][0] == "1" else raw[key][1] for key in keys)
            bit = int(code[0] == "1")
            if not code.startswith(q.pair.MARK[bit] if marked else "2121"):
                raise AssertionError((keys[0], code))
            return i, bit
        raise AssertionError("no departure at candidate ticks")

    counts = tuple(read(s, False)[0] for s in scans)
    markers = tuple(tuple(read(p, True) for p in group) for group in probes)
    test = tuple(int(raw[k]) for k in high)
    found = tuple(k[0] for k in hits if raw[k] == dock.MARKER)
    result = Output(engine, counts, markers, test, date, found)
    old = bits.count("1")
    for i, block in enumerate(blocks):
        state = int(old >= block.threshold)
        if counts[i] != old or test[i] != state:
            raise AssertionError(result)
        expected = [(0, state)]
        old = 0
        for op in block.ops:
            if op == "+":
                old += state
            else:
                state = (1-state) & int(op)
            expected.append((old, state))
        if tuple(expected) != markers[i]:
            raise AssertionError(result)
    if counts[-1] != old or test[-1] != int(old > 0) or found != ((date,) if alarm and not old else ()):
        raise AssertionError(result)
    return result


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("bits")
    p.add_argument("blocks", nargs="*", help="THRESHOLD:OPS, for example 1:1+0+ 2:1+")
    p.add_argument("--toggle", type=int, help="test the unbounded two-count recurrence")
    p.add_argument("--alarm", action="store_true")
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    blocks = tuple(Block(int(s), ops) for s, ops in (arg.split(":") for arg in args.blocks))
    if args.toggle is not None:
        if blocks or args.alarm:
            p.error("toggle takes only a bit and a number of visits")
        print(toggle(int(binary(args.bits)), args.toggle, args.backend))
    else:
        print(observe(args.bits, blocks, alarm=args.alarm, backend=args.backend))


if __name__ == "__main__":
    main()
