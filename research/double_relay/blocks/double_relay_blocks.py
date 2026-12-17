"""Online two-counter labels from fixed clock slots and three Boolean flags."""
import argparse
from typing import NamedTuple

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.double_relay.fixed.double_relay_fixed import _bits
from research.double_relay.fold.double_relay_fold import State, dispatch, step
from research.double_relay.guard.double_relay_guard import _digit, _number, _step, word
from research.double_relay.watch.double_relay_watch import _natural
from research.double_relay.wire.double_relay_wire import Geometry, Machine
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row


UNIT = (0, 0, 0, 0, 0)
BACK = (0, 0, 0, 2, 2)


def width(w):
    return 10*(1 << _natural(w))+2*w*w-8


def _capacity(m):
    w = 1
    while width(w) < m:
        w += 1
    if width(w) != m:
        raise ValueError("not a blocks geometry")
    return w


def _header(b):
    return 2*b, 2*b


def commands(bs):
    """Direct input copies only. No dynamic selection or balance calculation."""
    tape = []
    for i, b in enumerate(bs):
        for j, c in enumerate(bs[i+1:]):
            tape.extend(_header(c))
            tape.extend(UNIT*(1 << j))
        tape.extend(_header(b))
        tape.extend((0, 0, 0, 2*b, 0))
        for j, c in enumerate(bs[i+1:]):
            tape.extend(_header(c))
            tape.extend(BACK*(1 << j))
        tape.extend(BACK)
    return tape+[0, 0]


def install(y, w=None, *, backend="python"):
    y = _natural(y)
    if w is None:
        w = max(1, y.bit_length()-1)
    if not _natural(w):
        raise ValueError("use a positive upper width")
    q, *bs = _bits(y, w+1)
    g = Geometry(width(w))
    address = g.pin-17
    data = "".join(bit(37+j-address) for j in range(9+g.horizon, address))
    data += f"{9937:017b}"[::-1]
    for d in reversed(commands(bs)):
        data = _digit(d, data, backend)
    data += str(q)+"1"
    if len(data) != g.site-7:
        raise AssertionError("bad patch length")
    return Machine(g, Row(data, 9, LEFT))


class Slot(NamedTuple):
    digit: int
    role: str
    level: int

    @property
    def duration(self):
        return 2 if self.role in ("header", "judge") else 5

    def request(self, g):
        return 13*self.digit, g.site-9*self.digit-(18 if self.role == "header" else 0), 1


def clock(w):
    """A fixed list of reading times and role types for every input of this width."""
    j = 0
    for i in range(_natural(w)):
        for direction in ("debit", "credit"):
            for k in range(w-1-i):
                yield Slot(j, "header", i)
                j += 2
                for _ in range(1 << k):
                    yield Slot(j, direction, i)
                    j += 5
            if direction == "debit":
                yield Slot(j, "header", i)
                j += 2
                yield Slot(j, "bias", i)
            else:
                yield Slot(j, "last", i)
            j += 5
    yield Slot(j, "judge", w)


class Report(NamedTuple):
    tick: int
    pc: str
    zero: bool | None
    destination: str


class Flags(NamedTuple):
    enabled: bool = True
    pending: bool = False
    bit: bool = False


def issue(flags, role, raw):
    """The only remembered control values are the three Boolean flags."""
    enabled, pending, b = flags
    state = None
    if role == "header":
        b = bool(raw)
    elif role == "debit":
        if b:
            state = State("first", 0, 4+raw)
    elif role == "bias":
        if enabled:
            state = State("first", 0, 2*int(b)+raw)
    elif role == "credit":
        if b and pending:
            state = State("scan", 2, raw)
        pending = pending or b
    elif role == "last":
        if pending:
            state = State("scan", 1, raw)
        enabled, pending, b = pending, False, False
    elif role == "judge":
        state = State("scan", 0, raw)
        enabled, pending, b = False, False, False
    else:
        raise ValueError("unknown role")
    return Flags(enabled, pending, b), state


def online(w, samples):
    """Emit each report as soon as its opening clock sample arrives."""
    flags = Flags()
    for slot, raw in zip(clock(w), samples, strict=True):
        if raw not in (0, 1):
            raise ValueError("expected one bit per slot")
        flags, state = issue(flags, slot.role, raw)
        if state is not None:
            for j in range(slot.duration):
                yield Report(13*(slot.digit+j), *dispatch(state))
                state = step(state)


class Write(NamedTuple):
    tick: int
    site: int
    before: int
    incoming: int
    sign: int
    sent: int


class Trace(NamedTuple):
    samples: tuple
    reports: tuple
    writes: tuple
    edits: tuple
    date: int
    column: str
    spatial: int | None

    @property
    def missing(self):
        return next((t for t in range(11, len(self.column))
                     if self.column[t] != self.column[t-11]), None)

    @property
    def temporal(self):
        t = self.column.find("00")
        return t if t >= 0 else None


def replay(machine, *, edits=(), extra=12):
    """Advance the Rule 30 row. The online controller receives one bit per slot."""
    g, row = machine
    w = _capacity(g.capacity)
    edits = tuple(_natural(i) for i in edits)
    if len(set(edits)) != len(edits) or any(i >= w for i in edits):
        raise ValueError("choose distinct upper bit numbers")
    end = g.date+1+_natural(extra)
    lo = 1-end
    raw = int(cone(row, lo, g.site+2)[::-1], 2)
    slots = {s.digit: s for s in clock(w)}
    samples, writes, changes, column = [], [], [], []
    spatial = sent = None
    for t in range(end+1):
        def cell(j, width=1):
            return _number(raw, j-lo-t, width)

        if t < g.horizon:
            k, phase = divmod(t, 13)
            s = g.site-9*k
            if phase == 0:
                q = cell(s)
                if sent is not None:
                    assert q == sent
                d = 2*cell(s-18)+cell(s-13)
                assert cell(s+1) and cell(s-22, 22) == word(d)
                if k in slots:
                    slot = slots[k]
                    samples.append(cell(slot.request(g)[1]))
                if slot.role == "bias" and k == slot.digit+3:
                    incoming = q
                    payload = cell(s-18)
                    assert payload == samples[-2]
            if phase == 11:
                sign = cell(s-7)
                assert 2*sign+cell(s-2) == (d-q) % 4
                if slot.role == "bias" and k == slot.digit+4:
                    assert sign == payload ^ incoming
                    if slot.level in edits:
                        changes.append((t, s-7))
                        raw ^= 1 << (s-7-lo-t)
                    writes.append(Write(t-24, s-9, payload, incoming, sign, cell(s-7)))
                sent = cell(s-7)
        if writes and t == writes[-1].tick+26:
            assert cell(writes[-1].site) == writes[-1].sent
        if t == g.horizon:
            assert cell(g.pin) == sent and cell(g.pin-17, 17) == 9937
        column.append(str(cell(2)))
        if spatial is None and cell(1, 3) == 0:
            spatial = t
        raw = _step(raw)
    reports = tuple(online(w, samples))
    trace = Trace(tuple(samples), reports, tuple(writes), tuple(changes), g.date, "".join(column), spatial)
    assert len(writes) == w
    assert trace.temporal == spatial == (g.date if sent else None)
    assert trace.missing == (g.date+1 if sent else None)
    return trace


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("y", type=int)
    parser.add_argument("--width", type=int)
    parser.add_argument("--edit", type=int, action="append", default=[])
    args = parser.parse_args()
    machine = install(args.y, args.width)
    trace = replay(machine, edits=args.edit)
    print("digits", machine.geometry.capacity, "samples", len(trace.samples),
          "instructions", len(trace.reports))
    for d in trace.writes:
        print("tick", d.tick, "site", d.site, "before", d.before, "after", d.sent)
    print("destination", trace.reports[-1].destination, "first 00", trace.temporal)
