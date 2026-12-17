"""Two live transfer rates on independent natural inputs with five raw frame pins."""
import argparse
from typing import NamedTuple

from research.double_relay.frame import double_relay_frame as base
from research.double_relay.frame_pair import double_relay_frame_pair as pair
from research.double_relay.blocks.double_relay_blocks import Report
from research.double_relay.fold.double_relay_fold import State
from research.double_relay.frame_pair.double_relay_frame_pair import install
from research.double_relay.guard.double_relay_guard import _number, _step, word
from research.double_relay.watch.double_relay_watch import _natural
from research.general.orbits.orbits import cone


CODE = {
    **pair.CODE,
    "keep": ("decY", "low_scan", "low_scan"),
    "low_first": ("decY", "low_second", "keep3"),
    "low_second": ("decY", "low_save", "add2"),
    "low_save": ("incX", "low_first"),
    "low_scan": ("decX", "low_once", "judge"),
    "low_once": ("incY", "low_check"),
    "low_check": ("decX", "low_restore", "low_again"),
    "low_restore": ("incX", "low_scan"),
    "low_again": ("decX", "low_first", "low_first"),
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


def amount(n, mode):
    return 2*n+1 if mode else n


class Frame(pair.Frame):
    __slots__ = ()

    @property
    def remainder(self):
        return self.code in (base.EVEN, base.ODD) or self.code >= pair.BIAS

    def emit(self):
        """Read labels using the five launch pins and finite representatives."""
        q, c = self.q, self.code
        if c in (base.SKIP_Y, base.SKIP_X, pair.IDLE):
            return
        if c in (pair.TURN, pair.LEAVE):
            state = State("odd" if q else "even", int(c == pair.TURN), q)
            n = 2 if c == pair.TURN or q else 1
        elif c >= pair.DEBIT:
            state = State("alt_first" if q else "first", 0, 4 if c == pair.DEBIT else c-pair.BIAS)
            n = 5
        elif c in (base.DEBIT, base.EVEN, base.ODD):
            state = State("first" if q else "low_first", 0,
                          amount(2 if c == base.DEBIT else c-base.EVEN, q))
            n = 3 if c == base.DEBIT and not q else 5
        else:
            x = {base.CREDIT: 2, base.LAST: 1, base.JUDGE: 0}[c]
            state = State("scan" if q else "low_scan", x, q)
            n = 4+q if x else 2
        for i in range(n):
            slot = i if i < 2 else i+5-n
            yield Report(self.tick+78+13*slot, *dispatch(state))
            state = step(state)


def observe(row):
    """The decoder uses no supplied X, Y, width, date or number of frames."""
    for f in pair.observe(row):
        yield Frame(*f)


class Gate(NamedTuple):
    frame: Frame
    first: int
    second: int

    @property
    def units(self):
        return 2+self.first+self.second if self.frame.code == base.DEBIT else 1+self.first

    @property
    def phases(self):
        optional = (104,) if self.first else ()
        if self.frame.code == base.DEBIT and not self.second:
            return (78, 91)+optional+(130,)
        return (78, 91)+optional+(117, 130)


class Write(NamedTuple):
    frame: Frame
    sign: int
    mode: int

    @property
    def edit(self):
        return self.frame.tick+128, self.frame.site-88

    @property
    def pc(self):
        return "add" if self.mode else "keep"


class Transfer(NamedTuple):
    write: Write
    x: int
    increments: int
    y: int
    first: Frame


class Trace(NamedTuple):
    frames: tuple
    reports: tuple
    writes: tuple
    gates: tuple
    edits: tuple
    date: int
    column: str
    spatial: int | None

    @property
    def temporal(self):
        i = self.column.find("00")
        return None if i < 0 else i

    @property
    def missing(self):
        return next((t for t in range(11, len(self.column))
                     if self.column[t] != self.column[t-11]), None)

    def transfers(self):
        """Count the enabled INCY slots and include the new low at entry."""
        by_tick = {g.frame.tick: g for g in self.gates}
        for w in self.writes:
            i = 1+w.frame.tick//143
            n = increments = 0
            while self.frames[i].code in (base.SKIP_X, base.CREDIT, base.LAST):
                f = self.frames[i]
                if f.code != base.SKIP_X:
                    increments += by_tick[f.tick].units
                    n += 1
                i += 1
            if n:
                yield Transfer(w, n, increments, w.mode+increments, self.frames[i])


def replay(machine, *, edits=(), extra=12):
    """Evolve the physical tape. An edit index counts remainder frames from zero."""
    g, row = machine
    edits = tuple(_natural(i) for i in edits)
    if len(set(edits)) != len(edits):
        raise ValueError("duplicate edit")
    end = g.date+1+_natural(extra)
    lo = 1-end
    raw = int(cone(row, lo, g.site+2)[::-1], 2)
    frames, reports, writes, gates, changes, column = [], [], [], [], [], []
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
                frame = Frame(*pair._read(raw, t, s, s-lo-t))
                frames.append(frame)
                reports.extend(frame.emit())
                assert (frame.code == base.JUDGE) == (t+143 == g.horizon)
            if turn == 0:
                q = cell(j)
                if sent is not None:
                    assert q == sent
                d = 2*cell(j-18)+cell(j-13)
                assert d == pair.record(frame.code)[k]
                assert cell(j+1) and cell(j-22, 22) == word(d)
            if turn == 11:
                sign = cell(j-7)
                assert 2*sign+cell(j-2) == (d-q) % 4
                if frame.remainder and phase == 128:
                    assert sign == frame.q ^ (frame.code & 1) ^ int(frame.code >= pair.BIAS+2)
                    if len(writes) in edits:
                        changes.append((t, j-7))
                        raw ^= 1 << (j-7-lo-t)
                    writes.append(Write(frame, sign, cell(j-7)))
                sent = cell(j-7)
            if frame.remainder and phase == 130:
                w = writes[-1]
                assert cell(s-90) == w.mode
                reports[-1] = Report(t, *dispatch(State(w.pc, 0, 0)))
            if frame.code in (base.DEBIT, base.CREDIT, base.LAST):
                if phase == 104:
                    first = cell(s-72)
                if phase == 117:
                    gate = Gate(frame, first, cell(s-81))
                    assert gate.first == gate.second == frame.q
                    assert tuple(r.tick-frame.tick for r in frame.emit()) == gate.phases
                    gates.append(gate)
        if writes and t == writes[-1].frame.tick+143:
            assert cell(writes[-1].frame.site-99) == writes[-1].mode
        if t == g.horizon:
            assert cell(g.pin) == sent and cell(g.pin-17, 17) == 9937
        column.append(str(cell(2)))
        if spatial is None and cell(1, 3) == 0:
            spatial = t
        raw = _step(raw)
    if len(changes) != len(edits):
        raise ValueError("unknown remainder")
    trace = Trace(tuple(frames), tuple(reports), tuple(writes), tuple(gates), tuple(changes),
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
    trace = replay(install(args.x, args.y), edits=args.edit)
    print("frames", len(trace.frames), "instructions", len(trace.reports))
    for d in trace.transfers():
        print("sign", d.write.sign, "at", d.write.edit, "mode", d.write.mode,
              "X", d.x, "increments", d.increments, "next Y", d.y)
    print("destination", trace.reports[-1].destination, "first 00", trace.temporal)
