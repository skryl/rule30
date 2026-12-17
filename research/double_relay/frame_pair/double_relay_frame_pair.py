"""One five-cell reader for a 32-label Rule 30 program on independent X and Y."""
import argparse
from functools import lru_cache
from typing import NamedTuple

from research.double_relay.frame import double_relay_frame as base
from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.double_relay.blocks.double_relay_blocks import Report, UNIT
from research.double_relay.fixed.double_relay_fixed import _bits
from research.double_relay.fold.double_relay_fold import State, TABLE
from research.double_relay.guard.double_relay_guard import _digit, _evolve, _number, _step, word
from research.double_relay.watch.double_relay_watch import _natural
from research.double_relay.wire.double_relay_wire import Geometry, Machine
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row


IDLE, TURN, LEAVE, DEBIT = range(8, 12)
BIAS = 12
CODE = {
    **TABLE,
    "even": ("decX", "grow", "first"),
    "odd": ("decX", "shrink", "undo"),
    "grow": ("incY", "odd"),
    "shrink": ("decY", "even", "even"),
    "undo": ("decY", "alt_first", "alt_first"),
    "alt_first": ("decY", "alt_second", "add3"),
    "alt_second": ("decY", "alt_third", "keep2"),
    "alt_third": ("decY", "alt_fourth", "keep1"),
    "alt_fourth": ("decY", "alt_save", "add"),
    "alt_save": ("incX", "alt_first"),
    "add3": ("decY", "add2", "add2"),
}


def step(state):
    pc, x, y = state
    op, *exits = CODE[pc]
    if op == "incX":
        return State(exits[0], x+1, y)
    if op == "incY":
        return State(exits[0], x, y+1)
    if op == "decX":
        return State(exits[x == 0], max(0, x-1), y)
    if op == "decY":
        return State(exits[y == 0], x, max(0, y-1))
    return state


def dispatch(state):
    op = CODE[state.pc][0]
    zero = state.x == 0 if op == "decX" else state.y == 0 if op == "decY" else None
    return state.pc, zero, step(state).pc


def count(a, w):
    return (1 << _natural(a))+base.count(w)


def pack(x, y, *, rank=None):
    x, y = _natural(x), _natural(y)
    xs = _bits(x, x.bit_length() if rank is None else rank)
    return (1,)*len(xs)+(0,)+xs+_bits(y, y.bit_length())


def fields(bits):
    bits = tuple(bits)
    if any(b not in (0, 1) for b in bits):
        raise ValueError("expected binary fields")
    if 0 not in bits:
        return (), ()
    n = bits.index(0)
    return bits[n+1:2*n+1], bits[2*n+1:]


def _high(ys):
    rest = list(ys[2:])
    while rest and not rest[-1]:
        rest.pop()
    return tuple(rest)


def plan(xs, ys):
    """Use original input bits and fixed constants throughout both banks."""
    for i, c in enumerate(xs):
        yield from (IDLE+c,)*(1 << i)
    yield LEAVE
    bs = _high(ys)
    for i, c in enumerate(bs):
        yield from (DEBIT if c else IDLE,)*(1 << i)
    l, b = (tuple(ys)+(0, 0))[:2]
    yield BIAS+2*b+l
    for i, c in enumerate(bs):
        final = i+1 == len(bs)
        yield from (base.SKIP_X+c,)*((1 << i)-int(final))
        if final:
            yield base.LAST
    if bs:
        yield from base.plan(bs)
    else:
        yield base.JUDGE


@lru_cache(maxsize=8)
def fourth(code):
    pre = base.record(code)[:3]
    return pre[2]//2 ^ base._mask(pre)


@lru_cache(maxsize=16)
def record(code):
    if _natural(code) >= 16:
        raise ValueError("expected four command bits")
    if code < 8:
        return base.record(code)
    h = list(base.record(code-8)[:6])
    h[3] ^= 2
    h[4] ^= 2
    body = UNIT
    if code == TURN:
        body = (0, 2, 0, 0, 0)
    if code >= BIAS:
        body = (0, 0, 2*(code & 1), code & 2, 0)
    return tuple(h)+body


def encode(bits, *, backend="python"):
    xs, ys = fields(bits)
    g = Geometry(11*count(len(xs), len(_high(ys))+1))
    address = g.pin-17
    data = "".join(bit(37+j-address) for j in range(9+g.horizon, address))
    data += f"{9937:017b}"[::-1]
    for code in reversed(tuple(plan(xs, ys))):
        for d in reversed(record(code)):
            data = _digit(d, data, backend)
    data += "01"
    if len(data) != g.site-7:
        raise AssertionError("bad patch length")
    return Machine(g, Row(data, 9, LEFT))


def install(x, y, *, rank=None, backend="python"):
    return encode(pack(x, y, rank=rank), backend=backend)


class Frame(NamedTuple):
    tick: int
    site: int
    code: int
    q: int

    def requests(self):
        return tuple((self.tick, self.site-j, 1) for j in (0, 18, 40, 62, 84))

    @property
    def pins(self):
        legacy = self.code & 7
        extra = self.code >> 3
        return str(self.q)+f"{legacy:03b}"+str(extra ^ fourth(legacy))

    def emit(self):
        if self.code < 8:
            yield from base.Frame(*self).emit()
            return
        if self.code == IDLE:
            return
        if self.code in (TURN, LEAVE):
            state = State("odd" if self.q else "even", int(self.code == TURN), self.q)
            n = 2 if self.code == TURN or self.q else 1
        else:
            state = State("alt_first" if self.q else "first", 0,
                          4 if self.code == DEBIT else self.code-BIAS)
            n = 5
        for i in range(n):
            yield Report(self.tick+78+13*i, *dispatch(state))
            state = step(state)


def _read(raw, t, s, j):
    f = base._read(raw, t, s, j)
    mode = _number(raw, j-84) ^ fourth(f.code)
    return Frame(t, s, f.code+8*mode, f.q)


def observe(row):
    """Read only the row, extending finite cones until the ordinary judge."""
    if not row.data.endswith("1") or row.right != "0":
        raise ValueError("expected a finite patch ending at the rightmost one")
    s = row.start+len(row.data)-2
    start, limit = 0, 1
    while True:
        lo = s-84-242*(limit-1)
        raw = _evolve(int(cone(row, lo, s+2)[::-1], 2), 143*start)
        for i in range(start, limit):
            f = _read(raw, 143*i, s-99*i, s-lo-242*i)
            yield f
            if f.code == base.JUDGE:
                return
            raw = _evolve(raw, 143)
        start, limit = limit, 2*limit


class Payment(NamedTuple):
    frame: Frame
    sign: int
    selector: int

    @property
    def edit(self):
        return self.frame.tick+89, self.frame.site-61

    @property
    def pc(self):
        return "shrink" if self.selector else "grow"


def replay(machine, *, edits=(), extra=12):
    """Read all launches and the fixed detector, optionally editing X-turn signs."""
    g, row = machine
    edits = tuple(_natural(i) for i in edits)
    if len(set(edits)) != len(edits):
        raise ValueError("duplicate edit")
    end = g.date+1+_natural(extra)
    lo = 1-end
    raw = int(cone(row, lo, g.site+2)[::-1], 2)
    frames, reports, payments, changes, column = [], [], [], [], []
    spatial = sent = None
    for t in range(end+1):
        def cell(j, width=1):
            return _number(raw, j-lo-t, width)

        if t < g.horizon:
            i, phase = divmod(t, 143)
            k, turn = divmod(phase, 13)
            s = g.site-99*i
            j = s-9*k
            if phase == 0:
                frame = _read(raw, t, s, s-lo-t)
                frames.append(frame)
                reports.extend(frame.emit())
                assert (frame.code == base.JUDGE) == (t+143 == g.horizon)
            if turn == 0:
                q = cell(j)
                if sent is not None:
                    assert q == sent
                d = 2*cell(j-18)+cell(j-13)
                assert d == record(frame.code)[k]
                assert cell(j+1) and cell(j-22, 22) == word(d)
            if turn == 11:
                sign = cell(j-7)
                assert 2*sign+cell(j-2) == (d-q) % 4
                if phase == 89 and frame.code == TURN:
                    assert sign == frame.q
                    if len(payments) in edits:
                        changes.append((t, j-7))
                        raw ^= 1 << (j-7-lo-t)
                    payments.append(Payment(frame, sign, cell(j-7)))
                sent = cell(j-7)
            if frame.code == TURN:
                if phase == 91:
                    p = payments[-1]
                    assert cell(s-63) == p.selector
                    reports[-1] = Report(t, *dispatch(State(p.pc, 0, p.selector)))
                if phase == 102:
                    assert cell(s-70) == 1-payments[-1].selector
            if frame.code >= BIAS:
                b, l = divmod(frame.code-BIAS, 2)
                if phase == 104:
                    assert cell(s-90) == l
                if phase == 117:
                    assert cell(s-99) == b and cell(s-81) == frame.q ^ l
                if phase == 128:
                    assert cell(s-88) == frame.q ^ l ^ b
                if phase == 130:
                    assert cell(s-90) == frame.q ^ l ^ b
        if payments and t == payments[-1].frame.tick+143:
            assert cell(payments[-1].frame.site-99) == 1-payments[-1].selector
        if t == g.horizon:
            assert cell(g.pin) == sent and cell(g.pin-17, 17) == 9937
        column.append(str(cell(2)))
        if spatial is None and cell(1, 3) == 0:
            spatial = t
        raw = _step(raw)
    if len(changes) != len(edits):
        raise ValueError("unknown X turn")
    trace = base.Trace(tuple(frames), tuple(reports), tuple(payments), tuple(changes),
                       g.date, "".join(column), spatial)
    assert trace.temporal == spatial == (g.date if sent else None)
    assert trace.missing == (g.date+1 if sent else None)
    return trace


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--edit", type=int, action="append", default=[])
    args = parser.parse_args()
    machine = install(args.x, args.y)
    trace = replay(machine, edits=args.edit)
    print("frames", len(trace.frames), "instructions", len(trace.reports))
    for p in trace.writes:
        print("sign", p.sign, "tick", p.edit[0], "site", p.edit[1], "pc", p.pc)
    print("destination", trace.reports[-1].destination, "first 00", trace.temporal)
