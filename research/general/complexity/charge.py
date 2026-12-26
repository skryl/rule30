"""Addressed physical lookup and successive two-table NORs on one orbit.

A digit has one block of its binary weight in the eastern counter.
The operands and program are compiled independently. No arithmetic
answer, selected command or start time is an input to the printer.
"""
from dataclasses import dataclass
from functools import cache, cached_property

from research.general.lamp_stop import carrier29_rim_duet_balance as balance
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary
from .succinct import Copies, Join, Lit, Word, bit, prefix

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
