"""Addressed physical lookup and successive two-table NORs on one orbit.

A digit has one block of its binary weight in the eastern counter.
The operands and program are compiled independently. No arithmetic
answer, selected command or start time is an input to the printer.
"""
from dataclasses import dataclass
from functools import cache, cached_property

from research.general.lamp_stop import carrier29_rim_duet_balance as balance
from research.general.lamp_stop.carrier29_rim import CLOCK
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary
from .succinct import Copies, Join, Lit, Word, _number, bit, encode, prefix

TAPS = (2, 5, 1424, 1379, 1383, 1376, 14, 3, 0, 10, 1392, 1390, 1382, 1377, 1, 7)
STEP = 14666
SLOT = 715


def address(a: str) -> Word:
    w = Lit("")
    for i, b in enumerate(binary(a)[::-1]):
        w = Join(Copies(1 << i, Lit(b)), w)
    return w


@cache
def slot(b, p):
    return balance.pair.counter.slot(b, p)[::-1]


@cache
def plate(record):
    return balance.west((record,))


@dataclass(frozen=True)
class Machine:
    tables: tuple[Word, ...]
    digits: str
    enable: bool = True

    def __post_init__(self):
        binary(self.digits)
        if len(self.tables) not in (1, 2):
            raise ValueError("expected one or two tables")
        if self.enable not in (False, True):
            raise ValueError("expected an enable bit")

    @cached_property
    def w(self):
        return address(self.digits)

    @cached_property
    def block(self):
        return STEP*len(self.tables)

    @cached_property
    def padding(self):
        return 26*self.w.width

    @cached_property
    def program(self):
        return tuple(Join(Copies(self.padding, Lit("0")), v) for v in self.tables)

    @cached_property
    def pins(self):
        n = len(self.tables)
        return Join(Join(Copies(42*n*self.w.width, Lit("1")), Copies(133*n, self.w)),
                    Copies(28*n*self.w.width, Lit("0")))

    @cached_property
    def margin(self):
        return self.block*29*((max(v.width for v in self.program)+28)//29)

    def symbol(self, j):
        return tuple(bit(v, j) for v in self.program)

    def at(self, p):
        """One raw input cell without materializing the row."""
        if p <= -2:
            j = -p-2
            return int(plate(self.symbol(j//self.block))[j % (29*self.block)])
        k = p+1
        if k >= SLOT*self.pins.width:
            return balance.pair.counter.board("", self.enable)[k-SLOT*self.pins.width-1]
        i, r = divmod(SLOT*self.pins.width-1-k, SLOT)
        return int(slot(bit(self.pins, i), (23+5*i) % 29)[r])

    def row(self):
        """Expand an entire finite patch. Only use on small examples."""
        pieces = []
        for i in range(self.margin//self.block):
            j = (i % 29)*self.block
            pieces.append(plate(self.symbol(i))[j:j+self.block])
        left = plate((0,)*len(self.tables))
        e = balance.pair.counter.board(prefix(self.pins, self.pins.width), self.enable)
        tail = e.right
        return Row("".join(pieces)[::-1]+e.data[:-15], -1-self.margin, left, tail[20:]+tail[:20])

    def replay(self, backend="auto", rounds=2):
        """Scan the fixed detector, then use its first event as the reference."""
        if rounds < 1:
            raise ValueError("expected at least one round")
        row = self.row()
        through = 1025+self.block*27*self.w.width
        engine, t = first(row, balance.ALARM, through, backend, site=-480)
        if engine not in ("avx512", "avx2"):
            raise RuntimeError("native AVX runner required")
        if t is None:
            if self.enable:
                raise AssertionError("missing event")
            return engine, None, []
        if not self.enable:
            raise AssertionError("disabled board fired")
        if len(self.tables) == 1:
            windows = [(t+3310, -1556, 1), (t+5390, -2412, 1), (t+8700, -3499, 1)]
        else:
            windows = []
            for j in range(rounds):
                ref = t+21618*j
                dx = 7714*j
                windows.extend([(ref+8127, -3309-dx, 1), (ref+10780, -4366-dx, 12),
                                (ref+14090, -5442-dx, 1)])
        _, states = sample(row, windows, engine)
        return engine, t, states

    def race(self, j=0, backend="auto"):
        """Scan the three designated ports from tick zero and return the first.

        The finite replay bound depends on the address width and record
        number alone. Neither table contents nor the address value are
        consulted to choose a time, a site, or the replay bound.
        """
        if len(self.tables) != 2 or j < 0:
            raise ValueError("expected two tables and a nonnegative record number")
        row = self.row()
        through = 11805+29332*27*self.w.width+21618*j+58
        hits = []
        for k in range(3):
            site = -4366-7714*j+29*k
            engine, t = first(row, balance.ALARM, through, backend, site=site)
            if engine not in ("avx512", "avx2"):
                raise RuntimeError("native AVX runner required")
            if t is not None:
                hits.append((t, k))
        if not hits:
            if self.enable:
                raise AssertionError("no sum signal")
            return engine, None
        hits.sort()
        if not self.enable or (len(hits) > 1 and hits[0][0] == hits[1][0]):
            raise AssertionError(("unexpected or ambiguous sum signal", hits))
        return engine, hits[0]

    def gates(self, j=0, backend="auto"):
        """Ordinary board. Read sixteen cells on the first of the three signals."""
        engine, hit = self.race(j, backend)
        if hit is None:
            return engine, None
        t, m = hit
        x = -4355-7714*j
        windows = [(t, x-i, 1) for i in TAPS]
        windows.extend([(t, x-368, 3), (t+1, x-367, 1), (t+2, x-1488, 1),
                        (t+3, x-1809, 1)])
        _, values = sample(self.row(), windows, engine)
        return engine, (m, "".join(values[:16]), values[16:])

    def half(self, j=0, backend="auto"):
        """Ordinary board. Read at the same date for all table contents."""
        if len(self.tables) != 2 or not self.enable or j < 0:
            raise ValueError("expected two enabled tables and a nonnegative index")
        t = 11808+29332*(self.padding+int(self.digits or "0", 2))+21618*j
        x = -4308-7714*j
        return sample(self.row(), [(t, x, 4), (t+1, x+1, 1)], backend)


@dataclass(frozen=True)
class Addition:
    """One extra input at one specified record. No promise for later records."""
    machine: Machine
    index: int
    carry: int

    def __post_init__(self):
        if len(self.machine.tables) != 2 or not self.machine.enable:
            raise ValueError("expected two enabled tables")
        if self.index < 0 or self.carry not in (0, 1):
            raise ValueError("expected a nonnegative record number and a carry bit")

    def code(self):
        return (str(int(self.carry))+_number(self.index)
                +"".join(encode(v) for v in self.machine.tables)+self.machine.digits)

    @cached_property
    def change(self):
        """Return the lower site and two new bits in left-to-right order."""
        k = self.machine.padding+int(self.machine.digits or "0", 2)
        v = 11762+29332*k+21618*self.index
        n = 16098+29332*(k+self.index)
        # Low eight bits of Pilot.plate true at phase zero, then Pins.patch.
        p = 0xc8 ^ ((0 if self.carry else 3) << 6)
        for q in CLOCK[:(-v) % 29]:
            p ^= (p << 1) | (p << 2) | (0, 1, 3)[int(q)]
        return -n-7, format((p >> 6) & 3, "02b")

    def at(self, p):
        x, bits = self.change
        if x <= p < x+2:
            return int(bits[p-x])
        return self.machine.at(p)

    def row(self):
        """The Carry.seed literal margin ends on a whole period."""
        row = self.machine.row()
        m = max(max(v.width for v in self.machine.program),
                27*self.machine.w.width+self.index+1)
        start = -1-len(row.left)*((m+28)//29)
        data = row.left[::-1]*((row.start-start)//len(row.left))+row.data
        x, bits = self.change
        i = x-start
        return Row(data[:i]+bits+data[i+2:], start, row.left, row.right)

    def replay(self, backend="auto"):
        row = self.row()
        through = 1025+29332*27*self.machine.w.width
        engine, t = first(row, balance.ALARM, through, backend, site=-480)
        if engine not in ("avx512", "avx2") or t is None:
            raise RuntimeError("expected a physical start event on an AVX runner")
        _, values = sample(row, [(t+21618*self.index+10775, -4305-7714*self.index, 2)],
                           engine)
        return engine, t, int(values[0], 2)
