"""Fixed input slots, physical in-place parity writes and the padded Fold machine."""
import argparse
from functools import lru_cache
from typing import NamedTuple

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.double_relay.fold.double_relay_fold import State, _during
from research.double_relay.guard.double_relay_guard import _digit, _number, _step, word
from research.double_relay.watch.double_relay_watch import _natural
from research.double_relay.wire.double_relay_wire import Geometry, Machine, _inspect
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row


def width(w):
    """Digit count for w upper input bits and one live head bit."""
    return 10*(1 << _natural(w))-5*w-8


def _capacity(m):
    w = 1
    while width(w) < m:
        w += 1
    if width(w) != m:
        raise ValueError("not a fixed Fold geometry")
    return w


def _bits(v, count):
    if _natural(v) >= 1 << _natural(count):
        raise ValueError("input does not fit the field")
    return tuple((v >> i) & 1 for i in range(count))


def _number_of(bits):
    return sum(b << i for i, b in enumerate(bits))


class Slot(NamedTuple):
    remaining: int
    capacity: int
    start: int
    opening: int
    initial: int
    site: int

    @property
    def tick(self):
        return 13*self.opening

    @property
    def edit(self):
        return self.tick+24, self.site+2


def slots(g):
    for n in range(_capacity(g.capacity)-1, -1, -1):
        cap = (1 << n)-1
        start = g.capacity-width(n+1)
        j = start+5*cap+3
        yield Slot(n, cap, start, j, g.site-22*j-18, g.site-9*j-18)


def commands(bs):
    ds = []
    for i, b in enumerate(bs):
        if b not in (0, 1):
            raise ValueError("expected binary digits")
        cap = (1 << (len(bs)-1-i))-1
        ds.extend([0]*(5*cap+3)+[2*b, 0]+[0, 0, 0, 2, 2]*cap)
    return ds+[0, 0]


def install(y, w=None, *, backend="python"):
    """Enter X=0 and any Y. The width parameter excludes the low bit."""
    y = _natural(y)
    if w is None:
        w = max(1, y.bit_length()-1)
    if not _natural(w):
        raise ValueError("use at least one upper slot")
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


def split(a, y, rank, w=None, *, backend="python"):
    """Enter X=a*2**rank and Y=y from disjoint input fields."""
    a, y, rank = _natural(a), _natural(y), _natural(rank)
    if y >= 1 << (rank+2):
        raise ValueError("Y exceeds the lower field")
    if w is None:
        w = 1+rank+a.bit_length()
    if _natural(w) < rank+1:
        raise ValueError("rank exceeds width")
    return install((a << (rank+2)) | y, w, backend=backend)


def opening(machine):
    g, row = machine
    return row[g.site], tuple(row[s.initial] for s in slots(g))


@lru_cache(maxsize=128)
def _mask(pre, n):
    """Only the preceding upper digits contribute to the triangular mask."""
    w = len(pre)+n+1
    g = Geometry(width(w))
    j = tuple(slots(g))[len(pre)].opening
    data = ""
    for d in reversed(commands(pre+(0,)*(n+1))[:j+1]):
        data = _digit(d, data, "python")
    return int(data[-22*j-18])


def choose(pins):
    """Invert the designated raw opening sites, ordered by first contact."""
    pre = ()
    for p in pins:
        if p not in (0, 1):
            raise ValueError("expected binary pins")
        pre += (p ^ _mask(pre, len(pins)-1-len(pre)),)
    return pre


def assign(q, pins, *, backend="python"):
    if q not in (0, 1):
        raise ValueError("expected a binary low bit")
    return install(2*_number_of(choose(pins))+q, len(pins), backend=backend)


class Point(NamedTuple):
    tick: int
    state: State


class Write(NamedTuple):
    slot: Slot
    input: int
    incoming: int
    sign: int
    sent: int
    amount: int
    active: bool


class Trace(NamedTuple):
    points: tuple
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
                     if self.column[t-11] != self.column[t]), None)


def _later(ds, n):
    """Decode the unconsumed input from a suffix of opening commands."""
    return tuple(ds[len(ds)-width(j+1)+5*((1 << j)-1)+3] // 2 for j in range(n-1, -1, -1))


def replay(machine, *, rank=None, edits=(), extra=12):
    """Select active groups from the current physical openings and read every write.

    On the first pass rank gives the width of Y above the two low bits.
    Subsequent passes use every remaining bit. No initial values are cached.
    """
    g, row = machine
    fields = tuple(slots(g))
    w = len(fields)
    rank = w-1 if rank is None else _natural(rank)
    if rank >= w:
        raise ValueError("rank exceeds width")
    edits = tuple(_natural(i) for i in edits)
    if len(set(edits)) != len(edits) or any(i >= w for i in edits):
        raise ValueError("expected distinct slot numbers in range")
    end = g.date+1+_natural(extra)
    lo = 1-end
    raw = int(cone(row, lo, g.site+2)[::-1], 2)
    points, writes, changes, column = [], [], [], []
    active = True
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
                if k < g.capacity-2:
                    if k % 5 == 0:
                        n = g.capacity-k
                        ds = _inspect(cell(s-22*n, 22*n+2), n)
                        slot = next(f for f in fields if f.start <= k < f.start+5+10*f.capacity)
                        upper = _later(ds, slot.remaining)
                        amount = _number_of(upper)
                        i = (k-slot.start)//5
                        state = None
                        if i <= slot.capacity:
                            j = _number_of(upper[:rank] if not slot.start else upper)
                            if i < j or i == slot.capacity:
                                h = 0 if i == slot.capacity else j-i
                                b = ds[5*(slot.capacity-i)+3]//2
                                state = State("first", amount-h, 4*h+2*b+q)
                        else:
                            i -= slot.capacity+1
                            if i < amount:
                                state = State("scan", amount-i, 2*i+q)
                    if active and state is not None:
                        points.append(Point(t, _during(state, k % 5)))
                    if k == slot.opening:
                        incoming = q
                        payload = cell(slot.site)
                        assert d == 2*payload
                else:
                    points.append(Point(t, State("scan" if k == g.capacity-2 else "judge", 0, q)))
            if phase == 11:
                sign = cell(s-7)
                assert 2*sign+cell(s-2) == (d-q) % 4
                if k < g.capacity-2 and k == slot.opening+1:
                    assert sign == payload ^ incoming and (t, s-7) == slot.edit
                    if len(writes) in edits:
                        changes.append(slot.edit)
                        raw ^= 1 << (s-7-lo-t)
                    writes.append(Write(slot, payload, incoming, sign, cell(s-7), amount, active))
                    if not amount:
                        active = False
                sent = cell(s-7)
        if t == g.horizon:
            assert cell(g.pin) == sent and cell(g.pin-17, 17) == 9937
            points.append(Point(t, State("halt" if sent else "spin", 0, 0)))
        if writes and t == writes[-1].slot.tick+26:
            assert cell(writes[-1].slot.site) == writes[-1].sent
        column.append(str(cell(2)))
        if spatial is None and cell(1, 3) == 0:
            spatial = t
        raw = _step(raw)
    assert len(writes) == w
    trace = Trace(tuple(points), tuple(writes), tuple(changes), g.date, "".join(column), spatial)
    assert trace.temporal == spatial == (g.date if sent else None)
    assert trace.missing == (g.date+1 if sent else None)
    return trace


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("y", type=int)
    parser.add_argument("--width", type=int)
    parser.add_argument("--rank", type=int)
    parser.add_argument("--edit", type=int, action="append", default=[])
    args = parser.parse_args()
    machine = install(args.y, args.width)
    trace = replay(machine, rank=args.rank, edits=args.edit)
    print("opening", opening(machine), "first", trace.points[0].state)
    for write in trace.writes:
        slot = write.slot
        print("site", slot.site, "tick", slot.tick, "before", write.input, "after", write.sent,
              "transfer" if write.active else "padding", write.amount)
    print("exit", trace.points[-1].state, "first 00", trace.temporal, "missing high", trace.missing)
