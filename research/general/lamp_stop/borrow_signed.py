"""An eight-pair circuit for live increment, decrement and carry logic.

Constants correspond to reset, footer and pad in LampStopBorrowSigned*.lean.
Each printed digit is a pair of cells. The arithmetic results and control
are read from a Rule 30 orbit by borrow_chain, never used to build it.
"""

from dataclasses import dataclass

from research.general.rule30.rule30 import binary

# First index at control 0, second at control 1. Setting = 2*direction+enable.
RESETS = (
    ("00000001212123013", "00003010322130323", "00000033030123013", "00000300302031223"),
    ("00003010321300323", "00000121212101030", "00003030223123013", "30330303013131223"),
    ("00000333030123013", "00003030123123013", "00000012121230013", "00030330001120313"),
    ("00003030100310223", "00330303013131223", "00003330301120313", "00000112121232103"),
)
PACKETS = ("3313", "0000")
KEYS = ("00122012", "00122021", "00020202", "00000202")
# One footer and its common seven-pair exit state per truth table.
EXITS = (
    ("12200000", "2122202"), ("13000200", "2120202"),
    ("13012010", "2020202"), ("31010000", "2122120"),
    ("20110000", "2122202"), ("10121230", "0212212"),
    ("12030100", "2020200"), ("02101000", "2020202"),
    ("30010000", "2122202"), ("12203000", "0121212"),
    ("33031310", "2122120"), ("20231000", "2122120"),
    ("01010000", "2122120"), ("13012000", "1220212"),
    ("31132100", "2120202"), ("12300000", "0212212"),
)


@dataclass(frozen=True)
class Adjust:
    bits: str
    opcode: int = 10
    low: int = 1
    high: int = 3

    def __post_init__(self):
        binary(self.bits)
        if self.opcode not in range(16) or self.low not in range(4) or self.high not in range(4):
            raise ValueError("expected opcode 0..15 and settings 0..3")

    def head(self):
        packets = "".join(PACKETS[int(q)] for q in self.bits)
        return bytes(map(int, RESETS[self.low][self.high]+packets+EXITS[self.opcode][0]))

    def pad(self):
        return EXITS[self.opcode][1]

    def ticks(self):
        return 32+4*len(self.bits)

    def shift(self):
        return 14

    def probes(self, tick, j):
        """Sample the adjusted operand, polarity and difference, plus the exit state."""
        starts = range(17, 17+4*len(self.bits), 4)
        for dt, dx in ((3, 2), (9, 2), (9, 5)):
            yield [(tick+t+dt, j-t+dx, 1) for t in starts]
        end = starts.stop
        yield [(tick+end+i, j-end+i, 2) for i in range(8)]


@dataclass(frozen=True)
class Reading:
    adjusted: str
    polarity: str
    difference: str
    direction: int
    carry: int
    result: str


def read(probes, cells):
    """Decode raw samples without looking at the chosen instruction or input."""
    a, g, d, key = probes
    state = "".join(str(min(2, int(cells[p], 2))) for p in key)
    direction, carry = divmod(KEYS.index(state), 2)
    operand, polarity, difference = ("".join(cells[p] for p in w) for w in (a, g, d))
    result = "".join(str(int(x != y)) for x, y in zip(polarity, difference, strict=True))
    return Reading(operand, polarity, difference, direction, carry, result)
