"""Use a freshly incremented binary word as the operand of a second sum."""
from dataclasses import dataclass
from functools import lru_cache
from typing import NamedTuple

from research.double_tape_pent.overview.double_tape_pent import _dense, _mode, _read, install
from research.double_tape_pent.front.double_tape_pent_front import Cell, Train
from research.double_tape.remote.double_tape_remote import patch
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.two_feedback.five.two_feedback_five import PACKETS
from research.watch_head.fork.watch_head_fork import undo


ENTER = (1, 3, 2)
EXIT = (3, 2, 0)
REGISTER = (1, 4, 2)


@dataclass(frozen=True)
class _Reader(Cell):
    @property
    def ticks(self):
        return 92+self.gap

    @property
    def drift(self):
        return 42+self.gap

    def load(self, target, backend="auto"):
        controls = _dense((60081, 457941, 280621, 377568, 233232, 140453), target, backend)
        d = str(int(self.digit))
        near = undo(1, controls[:-1], d, backend)+d+"0"
        lower = undo(self.gap, near, "0", backend)+"0"*(2*self.gap)
        return _dense((441872,), lower, backend)


@dataclass(frozen=True)
class Word:
    """Two independent raw words, each represented by one pending bit per column."""

    x: int
    y: int
    width: int
    g: int = 4
    h: int = 4

    def __post_init__(self):
        if type(self.width) is not int or self.width < 0:
            raise ValueError("expected a nonnegative width")
        for n in (self.x, self.y):
            if type(n) is not int or n < 0 or n.bit_length() > self.width:
                raise ValueError("operand does not fit this width")
        for gap in (self.g, self.h):
            if type(gap) is not int or gap < 4 or gap % 4:
                raise ValueError("expected a positive multiple of four")

    @property
    def period(self):
        return 5836+(878+11*(self.g+self.h))*self.width

    def cells(self):
        for i in range(self.width):
            yield Cell(self.g, 1-((self.x >> i) & 1))
            yield _Reader(self.h, 1-((self.y >> i) & 1))

    def load(self, target="", backend="auto"):
        return Train(tuple(self.cells())).load(target, backend)

    def contacts(self, t=0, station=-2):
        """Physical write dates and sites, alternating between first and second sums."""
        return Train(tuple(self.cells())).contacts(t, station)


def compare(x, y, width=None, g=4, h=4):
    """Choose initial register 1 to compare x >= y. The high bit protects x+1."""
    if type(x) is not int or type(y) is not int or min(x, y) < 0:
        raise ValueError("expected nonnegative operands")
    n = max((x+1).bit_length(), y.bit_length()) if width is None else width
    if type(n) is not int or n < 1 or (x+1).bit_length() > n or y.bit_length() > n:
        raise ValueError("the width must fit x+1 and y")
    return Word(x, (1 << n)-1-y, n, g, h)


class Reading(NamedTuple):
    x: int
    y: int
    first: int
    saved: int
    second: int
    packet: int
    register: int


class Result(NamedTuple):
    phase: int
    first: int
    saved: int
    second: int
    columns: tuple[Reading, ...]


@lru_cache(maxsize=8)
def _lower(word, backend):
    return word.load(backend=backend)


def replay(word, q=1, *, edit=None, backend="auto", left="0", right="0"):
    """Observe one raw Rule 30 trajectory. Edits occur after sampling a command.

    edit=2*i toggles the first sum bit at column i, edit=2*i+1 the second.
    """
    if q not in range(3):
        raise ValueError("expected register 0, 1 or 2")
    pins = tuple(word.contacts())
    if edit is not None and edit not in range(len(pins)):
        raise ValueError("unknown write")
    row = install(_lower(word, backend), ENTER[q], left, right)
    windows = [(533, -248, 8)]
    for i, ((t, j), c) in enumerate(zip(pins, word.cells())):
        windows.extend(((t-1-c.gap, j-c.gap-1, 2*c.gap+2), (t, j-18, 19)))
        windows.append((t+78, j-35, 8) if i % 2 else (t+52, j-23, 8))
    windows.extend(_mode(word.period))
    flip = None if edit is None else pins[edit]
    words = iter(sample(row, windows, backend, flip=flip)[1])
    if PACKETS.index(packed(next(words))) != REGISTER[q]:
        raise AssertionError("wrong incoming register")
    log = []
    first = saved = second = 0
    for i in range(word.width):
        a, p, mid = next(words), packed(next(words)), next(words)
        b, r, out = next(words), packed(next(words)), next(words)
        x, y = 1-int(a[0]), 1-int(b[0])
        if (int(a[1:], 2) or int(b[1:], 2) or
                x != ((word.x >> i) & 1) or y != ((word.y >> i) & 1)):
            raise AssertionError("incorrect pending word or interval")
        w, z = p >> 18, r >> 18
        if p != 66332+(w << 18) or r != 60081+(z << 18):
            raise AssertionError("incorrect command")
        packet = PACKETS.index(packed(mid))
        c, h = int(q == 1), int(q == 2)
        sent = int(mid[2] == "1" and mid[7] == "0")
        kept = int(mid[7])
        stored = int(mid[5] == "1" and mid[2] == "0") ^ kept
        change_x, change_y = int(edit == 2*i), int(edit == 2*i+1)
        if (w != x ^ c or stored != w ^ change_x or kept != h
                or sent != ((x ^ change_x) & c) or z != stored ^ y ^ h):
            raise AssertionError("wrong stored digit, sum or carry")
        q = REGISTER.index(PACKETS.index(packed(out)))
        if int(q == 1) != sent or int(q == 2) != (stored+(y ^ change_y)+h)//2:
            raise AssertionError("wrong outgoing register")
        log.append(Reading(x, y, w, stored, z, packet, q))
        first |= w << i
        saved |= stored << i
        second |= (z ^ change_y) << i
    phase = _read(words)[0]
    if phase != EXIT[q]:
        raise AssertionError("incorrect stationary phase")
    return Result(phase, first, saved, second, tuple(log))


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--width", type=int)
    parser.add_argument("--g", type=int, default=4)
    parser.add_argument("--h", type=int, default=4)
    parser.add_argument("--edit", type=int)
    parser.add_argument("--scan", action="store_true")
    args = parser.parse_args()
    program = compare(args.x, args.y, args.width, args.g, args.h)
    record = replay(program, edit=args.edit)
    print("first sum", record.first, "stored", record.saved, "second sum", record.second)
    print("phase", record.phase, "at tick", program.period)
    if args.scan:
        board = patch([program], ENTER[1])
        sites = tuple(program.contacts(station=board.station))
        flip = sites[args.edit] if args.edit is not None else None
        print("candidate tick", board.date, "first hit", board.first(flip=flip))
