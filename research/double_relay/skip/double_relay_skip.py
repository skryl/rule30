"""One live sign selects entire Y strips on a 19-label two-counter board."""
import argparse
from functools import lru_cache
from typing import NamedTuple

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.double_relay.blocks.double_relay_blocks import Report
from research.double_relay.fold.double_relay_fold import State
from research.double_relay.frame.double_relay_frame import _mask
from research.double_relay.frame_pair.double_relay_frame_pair import fields, pack
from research.double_relay.guard.double_relay_guard import _digit, _evolve, _number, _step, word
from research.double_relay.watch.double_relay_watch import _natural
from research.double_relay.wire.double_relay_wire import Geometry, Machine
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row


IDLE, DEBIT, CHOOSE, PAIR, LAST, FINISH, CLOSE = 0, 1, 2, 4, 6, 7, 8
TURN, LEAVE, PRE_DEBIT, PRE_CREDIT, BIAS, EXIT = 12, 13, 14, 15, 16, 18
PINS = 0, 18, 40, 62, 84, 106

CODE = {
    "probe0": ("decX", "probe1", "first"),
    "probe1": ("decX", "probe0", "preA"),
    "preA": ("decY", "preB", "even"),
    "preB": ("decY", "preSave", "even"),
    "preSave": ("incX", "preA"),
    "first": ("decY", "second", "check0"),
    "second": ("decY", "save", "check1"),
    "save": ("incX", "first"),
    "check0": ("decX", "restore0", "spin"),
    "check1": ("decX", "restore1", "halt"),
    "restore0": ("incX", "even"),
    "restore1": ("incX", "odd"),
    "even": ("decX", "inc", "first"),
    "inc": ("incY", "even"),
    "odd": ("decX", "odd2", "first"),
    "odd2": ("decX", "gain", "first"),
    "gain": ("incY", "odd"),
    "spin": ("decY", "spin", "spin"),
    "halt": ("halt",),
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
    """X field width and canonical Y field width."""
    x = 1 << _natural(a)
    return x+5*(1 << (w-1))-1 if _natural(w) else x+3


def _bank(code, bits):
    for i, b in enumerate(bits):
        yield from (code if b else IDLE,)*(1 << i)


def _trim(bits):
    n = len(bits)
    while n and not bits[n-1]:
        n -= 1
    return tuple(bits[:n])


def plan(xs, ys):
    """Use input literals and constants. No simulated counter values enter the plan."""
    ys = _trim(ys)
    yield from _bank(TURN, xs)
    yield LEAVE
    yield from _bank(PRE_DEBIT, ys[1:])
    yield BIAS+(ys[0] if ys else 0)
    yield from _bank(PRE_CREDIT, ys[1:])
    yield EXIT+int(not ys)
    for i, b in enumerate(ys[:-1]):
        yield from _bank(DEBIT, ys[i+1:])
        yield CHOOSE+b
        yield from _bank(PAIR+b, ys[i+2:])
        yield CLOSE+2*b+ys[i+1]
    if ys:
        yield LAST
    yield FINISH


@lru_cache(maxsize=20)
def record(code):
    if _natural(code) > EXIT+1:
        raise ValueError("unknown frame tag")
    head = ()
    for i in reversed(range(5)):
        head += (2*((code >> i & 1) ^ _mask(head)),)
    d = 0
    if code in (TURN, LAST, CHOOSE+1):
        d = 2
    if code in (CLOSE, CLOSE+1, EXIT+1):
        d = 1
    return head+(sum(head) % 4, 0, 0, 0, 0, d)


def encode(bits, *, backend="python"):
    xs, ys = fields(bits)
    g = Geometry(11*count(len(xs), len(_trim(ys))))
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

    @property
    def pins(self):
        return str(self.q)+f"{self.code:05b}"

    def requests(self):
        return tuple((self.tick, self.site-j, 1) for j in PINS)

    @property
    def control(self):
        return self.code == TURN or CLOSE <= self.code < TURN

    def emit(self):
        """Finite representatives for the reports attached to these six raw cells."""
        c, q = self.code, self.q
        if c in (TURN, LEAVE):
            state = State(f"probe{q}", int(c == TURN), 0)
            n = 1
        elif c >= PRE_DEBIT and q:
            if c == PRE_DEBIT:
                state, n = State("preA", 0, 2), 3
            elif c == PRE_CREDIT:
                state, n = State("even", 1, 0), 2
            elif c < EXIT:
                state, n = State("preA", 0, c-BIAS), c-BIAS+1
            else:
                state, n = State("even", 0, 0), 1
        elif c == DEBIT and not q:
            state, n = State("first", 0, 2), 3
        elif CHOOSE <= c < PAIR and not q:
            state, n = State("first", 1, c-CHOOSE), 3+c-CHOOSE
        elif c == PAIR+q:
            state, n = State("odd" if q else "even", 2, 0), 4-q
        elif CLOSE+2*q <= c < CLOSE+2*q+2:
            state, n = State("odd" if q else "even", c & 1, 0), 3-q if c & 1 else 1
        elif c in (LAST, FINISH) and not q:
            state, n = State("first", 0, FINISH-c), 2+FINISH-c
        else:
            return
        for i in range(n):
            yield Report(self.tick+(78+13*i if i else 0), *dispatch(state))
            state = step(state)


def _read(raw, t, s, j):
    q, *pins = (_number(raw, j-k) for k in PINS)
    code = sum(b << (4-i) for i, b in enumerate(pins))
    if code > EXIT+1:
        raise ValueError("invalid command pins")
    return Frame(t, s, code, q)


def observe(row):
    """Read the moving frames from the row alone until the finish tag."""
    if not row.data.endswith("1") or row.right != "0":
        raise ValueError("expected a patch ending at the rightmost one")
    s = row.start+len(row.data)-2
    start, limit = 0, 1
    while True:
        lo = s-PINS[-1]-242*(limit-1)
        raw = _evolve(int(cone(row, lo, s+2)[::-1], 2), 143*start)
        for i in range(start, limit):
            f = _read(raw, 143*i, s-99*i, s-lo-242*i)
            yield f
            if f.code == FINISH:
                return
            raw = _evolve(raw, 143)
        start, limit = limit, 2*limit


def tally(reports):
    """Measure Y from successful DECY instructions until the first zero."""
    n = 0
    for r in reports:
        if r.pc == "save":
            continue
        if r.pc not in ("first", "second") or r.zero:
            break
        n += 1
    return n


def balance(frames):
    """Read one level from its initial head and the strip through its first tag."""
    n = 0
    q = None
    for f in frames:
        if q is None:
            q = f.q
        if f.code == DEBIT:
            n += 1
        elif f.code != IDLE:
            if f.code == LAST:
                return 1-q
            if f.code not in (CHOOSE, CHOOSE+1):
                break
            return n if q else 2*n+f.code-CHOOSE
    raise ValueError("expected an opening Y strip")


class Write(NamedTuple):
    frame: Frame
    sign: int
    mode: int

    @property
    def edit(self):
        return self.frame.tick+141, self.frame.site-97


class Level(NamedTuple):
    frame: Frame
    y: int
    reports: tuple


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
        i = self.column.find("00")
        return None if i < 0 else i

    @property
    def missing(self):
        return next((t for t in range(11, len(self.column))
                     if self.column[t] != self.column[t-11]), None)

    def levels(self):
        """Locate level entrances, then measure the corresponding live Y amounts."""
        for i, f in enumerate(self.frames):
            if f.code != EXIT and not CLOSE <= f.code < TURN:
                continue
            first = self.frames[i+1]
            end = next(z.tick+143 for z in self.frames[i+1:]
                       if z.code == LAST or CLOSE <= z.code < TURN)
            y = balance(self.frames[i+1:])
            yield Level(first, y, tuple(r for r in self.reports if first.tick <= r.tick < end))


def replay(machine, *, edits=(), extra=12):
    """Edit indices count X turns followed by Y level exits, starting at zero."""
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
                assert (frame.code == FINISH) == (t+143 == g.horizon)
            if turn == 0:
                q = cell(j)
                if sent is not None:
                    assert q == sent
                d = 2*cell(j-18)+cell(j-13)
                assert d == record(frame.code)[k]
                assert cell(j+1) and cell(j-22, 22) == word(d)
                if k >= 6:
                    assert q == frame.q
            if turn == 11:
                sign = cell(j-7)
                assert 2*sign+cell(j-2) == (d-q) % 4
                if phase == 141 and frame.control:
                    if len(writes) in edits:
                        changes.append((t, j-7))
                        raw ^= 1 << (j-7-lo-t)
                    writes.append(Write(frame, sign, cell(j-7)))
                sent = cell(j-7)
        if t == g.horizon:
            assert cell(g.pin) == sent and cell(g.pin-17, 17) == 9937
        column.append(str(cell(2)))
        if spatial is None and cell(1, 3) == 0:
            spatial = t
        raw = _step(raw)
    if len(changes) != len(edits):
        raise ValueError("unknown control write")
    trace = Trace(tuple(frames), tuple(reports), tuple(writes), tuple(changes),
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
    for i, w in enumerate(trace.writes):
        print("write", i, "at", w.edit, "sign", w.sign, "received", w.mode)
    for level in trace.levels():
        print("tick", level.frame.tick, "Y", level.y, "reports", len(level.reports))
    print("destination", trace.reports[-1].destination, "first 00", trace.temporal)
