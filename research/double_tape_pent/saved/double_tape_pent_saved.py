"""Two written bits return as the next two operands of one Rule 30 adder."""
from dataclasses import dataclass

from research.double_tape_pent.overview.double_tape_pent import Loop, _mode, _read
from research.double_tape_pent.report.double_tape_pent_report import patch
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two.five_maps.two_five_maps import codes

PHASE = (0, 2, 1, 4)
PACKET = (3, 0, 4, 1)
ROUTES = {"plain": (7, 4, 2), "up": (3, 3, 8), "down": (0, 3, 8)}
START, STOP = tuple(codes([3])), tuple(codes([1, 1]))
PAD = (140453,)*3


def _link(kind, pin):
    return (271450, 71852+(pin << 18))+PAD+tuple(codes(ROUTES[kind]))


@dataclass(frozen=True)
class Instruction:
    """The second pin complements the carry for an 'add' instruction."""

    kind: str
    low: int
    high: int

    def __post_init__(self):
        if not (self.kind == "add" or self.kind in ROUTES):
            raise ValueError("expected add, up, down or plain")
        if any(b not in (0, 1) for b in (self.low, self.high)):
            raise ValueError("binary pins required")

    @property
    def add(self):
        return self.kind == "add"

    def loop(self):
        if self.add:
            head = (tuple(codes([8, 2]))+(269965, 251277, 144345+((1-self.low) << 18))+
                    PAD+tuple(codes([2, 5, 0])))
        else:
            head = _link(self.kind, self.low)
        return Loop(START+head+_link("plain", self.high)+STOP)

    def pins(self):
        """Tick and physical site of the two raw writes, relative to entry."""
        return ((639, -295), (782, -361)) if self.add else ((574, -265), (717, -331))

    def windows(self):
        (t, j), (s, k) = self.pins()
        return ((559, -260, 8), (t-2, j-2, 1), (t, j, 1),
                (t+128, j-61, 8), (s-2, k-2, 1), (s, k, 1), (s+128, k-61, 8))


INC = Instruction("up", 1, 0)
DEC = Instruction("down", 1, 0)
HOLD = Instruction("plain", 0, 0)
CYCLE = Instruction("add", 0, 1)


def _packet(word):
    value = (packed(word) >> 2 & 1)+2*(packed(word) >> 7 & 1)
    if packed(word) != PACKETS[PACKET[value]]:
        raise AssertionError("unexpected register packet")
    return value


@dataclass(frozen=True)
class Reading:
    """Unmodified writes and the post-intervention pair on the physical row."""

    before: int
    low_pin: int
    low_raw: int
    middle: int
    high_pin: int
    high_raw: int
    after: int
    station: int


def replay(program, initial=0, *, edits=(), full=False, backend="auto"):
    """Return the patch, measured readings and exact physical interventions.

    Each edit is a pair (operation, digit), both zero-based. The optional
    changes happen after sampling the write and before the next tick.
    """
    if type(initial) is not int or initial not in range(4):
        raise ValueError("expected a value from zero through three")
    program = tuple(program)
    edits = tuple(edits)
    if (len(set(edits)) != len(edits) or
            any(i not in range(len(program)) or j not in (0, 1) for i, j in edits)):
        raise ValueError("invalid or duplicate write edit")
    board = patch([u.loop() for u in program], PHASE[initial], full=full, backend=backend)
    changes = []
    windows = list(_mode(0))
    for i, u in enumerate(program):
        t = board.ticks[i]
        windows.extend((t+a, j, w) for a, j, w in u.windows())
        windows.extend(_mode(board.ticks[i+1]))
        for d, (a, j) in enumerate(u.pins()):
            if (i, d) in edits:
                changes.append((t+a, j))
    words = iter(sample(board.row, windows, backend, flips=changes)[1])
    station = _read(words)[0]
    readings = []
    for i, u in enumerate(program):
        before = _packet(next(words))
        p, lo = (int(next(words)) ^ u.add for _ in range(2))
        middle = _packet(next(words))
        q, hi = (int(next(words)) for _ in range(2))
        after = _packet(next(words))
        if (p, q) != (u.low, u.high) or station != PHASE[before]:
            raise AssertionError("the next payload did not receive the saved pair and pins")
        station = _read(words)[0]
        if (after != (lo ^ ((i, 0) in edits))+2*(hi ^ ((i, 1) in edits)) or
                station != PHASE[after] or middle >> 1 != after & 1):
            raise AssertionError("the new pair did not reach the return packet")
        readings.append(Reading(before, p, lo, middle, q, hi, after, station))
    return board, readings, tuple(changes)


if __name__ == "__main__":
    board, readings, _ = replay([CYCLE]*3)
    for t, r in zip(board.ticks, readings):
        print(t, r)
    print("report ticks", board.hits())
