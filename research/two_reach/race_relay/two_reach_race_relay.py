"""Conditional arithmetic through the measured Compass zero on one cone."""
from dataclasses import dataclass
from functools import lru_cache

from research.double_tape.overview.double_tape import _natural, _stock
from research.double_tape.geometric.double_tape_geometric import stock58
from research.double_tape.socket_add.double_tape_socket_add import HANDOFF, LOW, template
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.two.five_arrival.two_five_arrival import _border, control, size
from research.two.five_rearm.two_five_rearm import Command, compile_program, launch
from research.two.five_velocity.two_five_velocity import _load, _measure, _trace
from research.two_reach.race_feedback.two_reach_race_feedback import XOR, circuit, preload
from research.watch_head.fork.watch_head_fork import undo


def _width(v):
    _natural(v)
    return max(0, (v.bit_length()-1)//2)


@dataclass(frozen=True)
class Relay:
    value: int
    width: int
    n: int = 0

    def __post_init__(self):
        _natural(self.value, self.width, self.n)
        if self.value >= 4**(self.width+1):
            raise ValueError("operand does not fit")

    @property
    def slots(self):
        return size(self.n+1)

    @property
    def handoff(self):
        return HANDOFF+8*self.width

    @property
    def ticks(self):
        return 78+820*self.slots+680+self.handoff

    @property
    def cells(self):
        return 143+940*self.slots+7751-LOW+16*self.width


@lru_cache(maxsize=16)
def socket(d, target, backend="auto"):
    """Preset the release target below the bank for either incoming magnitude."""
    width = 18+16*d.width
    bank = template(d.value, d.width)
    bits = f"{bank & ((1 << width)-1):0{width}b}"[::-1]
    if target:
        stock = packed(stock58(201, 2*d.handoff))
        trace = _trace(bank | (stock << (width+17)), d.handoff)
        bits = undo(d.handoff, target, trace, backend)+bits
    upper = control(1, 0, backend)
    return undo(680, bits, _trace(packed(upper), 680), backend)+upper


@lru_cache(maxsize=8)
def relay(d, target="", backend="auto"):
    ray = -940*d.slots
    low = undo(820*d.slots, socket(d, target, backend), _border(ray), backend)
    return _load(low+_stock(ray, -ray-13), backend)


@dataclass(frozen=True)
class Chain:
    commands: tuple
    a: Command
    b: Relay
    c: Command

    @property
    def date(self):
        return 13*len(self.commands)

    @property
    def site(self):
        return 2-6*len(self.commands)

    @property
    def ticks(self):
        return self.date+3+self.a.ticks+self.b.ticks+self.c.ticks

    @property
    def cells(self):
        return 19*len(self.commands)+2+self.a.cells+self.b.cells+self.c.cells

    @property
    def pad(self):
        return max(self.ticks-self.cells, 0)


def build(x, y, h, mask=XOR, *, a=0, b=3, c=0, n=0, stationary=False):
    """Use the short open chain by default. Optional stationary timing."""
    commands = circuit(x, y, h, mask)
    da, db = Command(0, _width(a), a), Relay(b, _width(b), n)
    k = _width(c)
    gap = 8*(da.k+db.width+k)+120*db.slots+6*len(commands)-67
    return Chain(commands, da, db, Command((gap+12927)//12928 if stationary else 0, k, c))


@lru_cache(maxsize=8)
def program(w, target="", backend="auto"):
    if w.pad:
        target = (undo(w.pad, target, "0", backend) if target else "")+"0"*(2*w.pad)
    high = compile_program([w.c], target, backend)
    middle = relay(w.b, high, backend)
    return preload(w.commands, compile_program([w.a], middle, backend), backend)


@dataclass(frozen=True)
class Reading:
    coincidence: int
    decision: int
    low: int
    borrow: int
    count: int
    hit: int
    middle: int
    overflow: int
    high: int
    outgoing: int


def replay(w, q, *, target="", flip=False, backend="auto"):
    """One raw run, optionally with a one-site intervention at the decision."""
    x = launch(program(w, target, backend), q)
    windows = [(w.date-130, w.site+58, 8), (w.date, w.site, 1)]
    t, j = w.date+3, w.site-1

    def bank(tick, site, k):
        windows.append((tick+5911, site+5911+200, 1))
        windows.append((tick+5922, site+5922+182, 4))
        for i in range(1, k+1):
            windows.append((tick+HANDOFF+8*i, site+HANDOFF+LOW-8*i, 7))
        windows.append((tick+HANDOFF+8*k, site+HANDOFF+LOW-8*k, 2))

    bank(t+w.a.opening, j-w.a.pin+w.a.opening, w.a.k)
    t, j = t+w.a.ticks, j+w.a.ticks-w.a.cells
    t, j = t+78+820*w.b.slots, j-65-120*w.b.slots
    windows.append((t, j, 202*w.b.slots))
    t, j = t+680, j+680-7751
    bank(t, j, w.b.width)
    t, j = t+w.b.handoff, j+w.b.handoff+LOW-16*w.b.width
    bank(t+w.c.opening, j-w.c.pin+w.c.opening, w.c.k)
    windows.append((w.ticks+w.pad, w.ticks-w.cells-w.pad-len(target), len(target)+2))
    _, words = sample(x, windows, backend, flip=(w.date, w.site) if flip else None)
    raw = iter(words)

    def read(k, subtract):
        pulse = int(next(raw))
        pair = next(raw)
        assert int(pair[2:], 2) == 1-pulse
        value = int(pair[:2], 2)
        for i in range(1, k+1):
            bits = next(raw)
            value += (3-int(bits[6])-2*int(bits[3]))*4**i
        bit, guard = next(raw)
        assert guard == "1"
        return pulse, 4**(k+1)-1-value if subtract else value, int(bit)

    event, decision = int(next(raw)[5]), int(next(raw))
    gate, low, u = read(w.a.k, True)
    assert gate == decision ^ int(flip)
    count = _measure(next(raw))
    hit, middle, v = read(w.b.width, False)
    trigger, high, out = read(w.c.k, True)
    assert trigger == 1-v and next(raw) == target+str(out)+"1"
    return Reading(event, decision, low, u, count, hit, middle, v, high, out)
