"""Three independently encoded inputs to a repeating Rule 30 full adder."""
from dataclasses import dataclass
from functools import cache

from research.general.lamp_stop import carrier29_rim_duet_balance as balance
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row
from .succinct import Word, bit, encode

BLOCK = 44713
PERIOD = 29*BLOCK
START = 1025
STEP = 32915
SHIFT = BLOCK-STEP


@cache
def plate(bits):
    """East to west. The extra passive slot is between the two triples."""
    first_half = "".join(balance.code(x) for x in bits)
    second_half = "".join(balance.code(1-x) for x in bits)
    field = first_half+balance.pair.counter.SLOTS[0]+second_half
    return balance.pair.field(field*29, 23)[::-1]


@dataclass(frozen=True)
class Stream:
    tables: tuple[Word, Word, Word]
    enable: bool = True

    def __post_init__(self):
        if len(self.tables) != 3 or self.enable not in (False, True):
            raise ValueError("expected three tables and an enable bit")

    def code(self):
        return str(int(self.enable))+"".join(map(encode, self.tables))

    def symbol(self, j):
        return tuple(bit(v, j) for v in self.tables)

    def at(self, p):
        if p <= -2:
            j = -p-2
            return int(plate(self.symbol(j//BLOCK))[j % PERIOD])
        return balance.pair.counter.board("", self.enable)[p]

    def row(self):
        """Expand only for short tests. Outer phases are shared by every input."""
        n = max(v.width for v in self.tables)
        length = 29*((n+28)//29)
        pieces = []
        for j in range(length):
            i = (j % 29)*BLOCK
            pieces.append(plate(self.symbol(j))[i:i+BLOCK])
        right = balance.pair.counter.board("", self.enable)
        data = "".join(pieces)[::-1]+right.data[:-15]
        return Row(data, -1-length*BLOCK, plate((0, 0, 0)), right.right[20:]+right.right[:20])

    def replay(self, rounds=3, backend="auto"):
        """Report the detector and two consecutive physical windows per record."""
        if rounds < 1:
            raise ValueError("expected a positive number of records")
        row = self.row()
        engine, start = first(row, balance.ALARM, START, backend, site=-480)
        if engine not in ("avx512", "avx2"):
            raise RuntimeError("native AVX runner required")
        if start is None:
            if self.enable:
                raise AssertionError("start pulse missing")
            return engine, None, []
        if not self.enable:
            raise AssertionError("unexpected start pulse")
        windows = []
        for j in range(rounds):
            t = start+16686+STEP*j
            x = -6448-SHIFT*j
            windows.extend([(t, x-2, 5), (t+1, x-1, 3)])
        _, values = sample(row, windows, engine)
        return engine, start, list(zip(values[::2], values[1::2]))
