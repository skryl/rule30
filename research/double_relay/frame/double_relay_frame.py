"""Read Fold instructions every 143 ticks from four simultaneous Rule 30 cells."""
import argparse
from functools import lru_cache
from typing import NamedTuple

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.double_relay.blocks.double_relay_blocks import BACK, UNIT, Report
from research.double_relay.fixed.double_relay_fixed import _bits
from research.double_relay.fold.double_relay_fold import State, dispatch, step
from research.double_relay.guard.double_relay_guard import _digit, _evolve, _number, _step, word
from research.double_relay.watch.double_relay_watch import _natural
from research.double_relay.wire.double_relay_wire import Geometry, Machine
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row


SKIP_Y, DEBIT, SKIP_X, CREDIT, EVEN, ODD, LAST, JUDGE = range(8)


def count(w):
    """Frame count for a canonical input with w upper bits."""
    return 2*(1 << _natural(w))-w-1


@lru_cache(maxsize=7)
def _mask(pre):
    data = _digit(0, "", "python")
    for d in reversed(pre):
        data = _digit(d, data, "python")
    return int(data[4])


@lru_cache(maxsize=8)
def record(code):
    if _natural(code) >= 8:
        raise ValueError("expected a three-bit header")
    pre = ()
    for i in (2, 1, 0):
        pre += (2*(((code >> i) & 1) ^ _mask(pre)),)
    body = BACK if code in (SKIP_X, CREDIT, LAST) else UNIT
    if code == ODD:
        body = (0, 0, 0, 2, 0)
    return pre+pre[::-1]+body


def plan(bs):
    """The third pin of each variable frame is an original binary input bit."""
    if not bs or any(b not in (0, 1) for b in bs) or (len(bs) > 1 and bs[-1] != 1):
        raise ValueError("expected canonical little-endian upper bits")
    for i, b in enumerate(bs):
        for j, c in enumerate(bs[i+1:]):
            yield from (SKIP_Y+c,)*(1 << j)
        yield EVEN+b
        for j, c in enumerate(bs[i+1:]):
            final = i+j+2 == len(bs)
            yield from (SKIP_X+c,)*((1 << j)-int(final))
            if final:
                yield LAST
    yield JUDGE


def install(y, *, backend="python"):
    y = _natural(y)
    w = max(1, y.bit_length()-1)
    q, *bs = _bits(y, w+1)
    g = Geometry(11*count(w))
    address = g.pin-17
    data = "".join(bit(37+j-address) for j in range(9+g.horizon, address))
    data += f"{9937:017b}"[::-1]
    for code in reversed(tuple(plan(bs))):
        for d in reversed(record(code)):
            data = _digit(d, data, backend)
    data += str(q)+"1"
    if len(data) != g.site-7:
        raise AssertionError("bad patch length")
    return Machine(g, Row(data, 9, LEFT))


class Frame(NamedTuple):
    tick: int
    site: int
    code: int
    q: int

    def requests(self):
        return tuple((self.tick, self.site-j, 1) for j in (0, 18, 40, 62))

    def emit(self):
        if self.code in (SKIP_Y, SKIP_X):
            return
        if self.code == DEBIT:
            state = State("first", 0, 4+self.q)
        elif self.code in (EVEN, ODD):
            state = State("first", 0, 2*(self.code-EVEN)+self.q)
        else:
            state = State("scan", {CREDIT: 2, LAST: 1, JUDGE: 0}[self.code], self.q)
        for i in range(2 if self.code == JUDGE else 5):
            yield Report(self.tick+78+13*i, *dispatch(state))
            state = step(state)


def _read(raw, t, s, j):
    code = 4*_number(raw, j-18)+2*_number(raw, j-40)+_number(raw, j-62)
    return Frame(t, s, code, _number(raw, j))


def observe(row):
    """Stream exact observations from the row alone, stopping at the first 111.

    Geometric extensions recompute larger finite cones as needed. There is
    no supplied width, digit length, receiver date or termination bound.
    """
    if not row.data.endswith("1") or row.right != "0":
        raise ValueError("expected a finite patch ending at the rightmost one")
    s = row.start+len(row.data)-2
    start, limit = 0, 1
    while True:
        lo = s-62-242*(limit-1)
        raw = _evolve(int(cone(row, lo, s+2)[::-1], 2), 143*start)
        for i in range(start, limit):
            f = _read(raw, 143*i, s-99*i, s-lo-242*i)
            yield f
            if f.code == JUDGE:
                return
            raw = _evolve(raw, 143)
        start, limit = limit, 2*limit


class Write(NamedTuple):
    frame: Frame
    sign: int
    sent: int

    @property
    def edit(self):
        return self.frame.tick+128, self.frame.site-88

    @property
    def pc(self):
        return "add" if self.sent else "keep"


class Trace(NamedTuple):
    frames: tuple
    reports: tuple
    writes: tuple
    edits: tuple
    date: int
    column: str
    spatial: int | None

    @property
    def temporal(self):
        t = self.column.find("00")
        return t if t >= 0 else None

    @property
    def missing(self):
        return next((t for t in range(11, len(self.column))
                     if self.column[t] != self.column[t-11]), None)


def replay(machine, *, edits=(), extra=12):
    """Instrument the orbit through the detector date and optional PC edits."""
    g, row = machine
    edits = tuple(_natural(i) for i in edits)
    if len(set(edits)) != len(edits):
        raise ValueError("duplicate edit")
    end = g.date+1+_natural(extra)
    lo = 1-end
    raw = int(cone(row, lo, g.site+2)[::-1], 2)
    frames, reports, writes, changes, column = [], [], [], [], []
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
                assert (frame.code == JUDGE) == (t+143 == g.horizon)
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
                if phase == 128 and frame.code in (EVEN, ODD):
                    assert sign == (frame.code-EVEN) ^ frame.q
                    if len(writes) in edits:
                        changes.append((t, j-7))
                        raw ^= 1 << (j-7-lo-t)
                    writes.append(Write(frame, sign, cell(j-7)))
                sent = cell(j-7)
            if frame.code in (EVEN, ODD):
                if phase == 117:
                    assert cell(s-99) == frame.code-EVEN and cell(s-81) == frame.q
                if phase == 130:
                    w = writes[-1]
                    assert cell(s-90) == w.sent
                    # A forced PC is a fresh live state at this instant.
                    reports[-1] = Report(t, *dispatch(State(w.pc, 0, 0)))
        if writes and t == writes[-1].frame.tick+143:
            assert cell(writes[-1].frame.site-99) == writes[-1].sent
        if t == g.horizon:
            assert cell(g.pin) == sent and cell(g.pin-17, 17) == 9937
        column.append(str(cell(2)))
        if spatial is None and cell(1, 3) == 0:
            spatial = t
        raw = _step(raw)
    if len(changes) != len(edits):
        raise ValueError("unknown remainder frame")
    trace = Trace(tuple(frames), tuple(reports), tuple(writes), tuple(changes),
                  g.date, "".join(column), spatial)
    assert trace.temporal == spatial == (g.date if sent else None)
    assert trace.missing == (g.date+1 if sent else None)
    return trace


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("y", type=int)
    parser.add_argument("--edit", type=int, action="append", default=[])
    args = parser.parse_args()
    machine = install(args.y)
    trace = replay(machine, edits=args.edit)
    print("frames", len(trace.frames), "instructions", len(trace.reports))
    for d in trace.writes:
        print("sign", d.sign, "tick", d.edit[0], "site", d.edit[1], "pc", d.pc, "Y", d.sent)
    print("destination", trace.reports[-1].destination, "first 00", trace.temporal)
