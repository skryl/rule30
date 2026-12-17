"""Two binary debits. The first written word physically feeds the second."""

from dataclasses import dataclass

from research.double_relay.guard.double_relay_guard import _dense
from research.double_tape.overview.double_tape import _natural
from research.double_tape.three.double_tape_three import CODE, PERIOD
from research.double_tape.three_borrow.double_tape_three_borrow import CLOCK, _key, _map
from research.double_tape.three_cycle.double_tape_three_cycle import LABEL, RELEASE, _mode, _read, _supply
from research.double_tape.three_report.double_tape_three_report import Patch, patch
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.two_feedback.five.two_feedback_five import PACKETS

LITERAL = (164146, 426290)
FINISH = (CLOCK, CLOCK, 161768, CLOCK)
PACKET = (3, 4, 0, 1)
START = ((False, False, True), (True, False, True))
CARRY = ((False, True, False), (True, False, False))


@dataclass(frozen=True)
class Tandem:
    """One stationary dual scan. Table indices are trits 0, 1, 2.

    Route order is (B,C) = 00, 01, 10, 11 for terminal borrows B,C.
    The default enables start one debit on trit 0 and two on trit 2.
    """

    width: int
    amount: int
    first: tuple[bool, ...] = START[0]
    second: tuple[bool, ...] = START[1]
    route: tuple[int, ...] = (2, 0, 1, 1)

    def __post_init__(self):
        _natural(self.width, self.amount)
        if self.amount.bit_length() > self.width:
            raise ValueError("operand does not fit")
        for name in ("first", "second"):
            table = tuple(getattr(self, name))
            if len(table) != 3 or any(b not in (0, 1) for b in table):
                raise ValueError("expected three enable bits")
            object.__setattr__(self, name, table)
        object.__setattr__(self, "route", tuple(self.route))
        if len(self.route) != 4 or any(s not in (0, 1, 2) for s in self.route):
            raise ValueError("expected four trits")

    @property
    def blocks(self):
        return (5*self.width-44+100)//101

    @property
    def legs(self):
        return 4+6*self.blocks

    @property
    def pad(self):
        return 44+101*self.blocks-5*self.width

    @property
    def period(self):
        return 5758+7373*self.blocks

    def commands(self):
        def enter(s):
            q = 1 if s == 4 else 2 if s == 3 else 0
            return PACKET[2*self.first[q]+self.second[q]]
        yield from _map(map(enter, range(5)))
        for i in range(self.width):
            yield LITERAL[(self.amount >> i) & 1]
            yield from FINISH

    def _decoder(self, s):
        before = (s-self.pad) % 5
        target = self.route[2*int(before in (0, 1))+int(before in (1, 4))]
        return LABEL[(target-1) % 3]

    def load(self, target="", backend="auto"):
        tail = _key(target, 0, self.legs, backend)
        lower = _supply(tail, backend)
        stream = RELEASE + tuple(self.commands()) + (CLOCK,)*self.pad
        stream += _map(map(self._decoder, range(5)))
        data = _dense(stream, lower, backend)
        if len(data) != len(target)+self.period:
            raise AssertionError("unbalanced return")
        return data


def limbs(width, amount, limb=8):
    """Each literal is supplied once, low limb first. No computed borrows."""
    _natural(width, amount, limb)
    if not width or amount.bit_length() > width or not 1 <= limb <= 8:
        raise ValueError("expected a nonempty word and limbs of 1 to 8 bits")
    return tuple(Tandem(min(limb, width-j), (amount >> j) % (1 << limb),
                        *(CARRY if j else START)) for j in range(0, width, limb))


@dataclass(frozen=True)
class Reading:
    width: int
    tick: int
    before: int
    enable: tuple[int, int]
    opened: int
    middle: int
    output: int
    borrow: tuple[int, int]
    after: int


@dataclass(frozen=True)
class Run:
    board: Patch
    entries: tuple[Reading, ...]
    flip: tuple[int, int] | None

    def word(self, field):
        """Join actual low-to-high observations from this one trajectory."""
        out = 0
        for e in reversed(self.entries):
            out = (out << e.width) | getattr(e, field)
        return out

    def hits(self, through=None, backend="auto"):
        return self.board.hits(through, flip=self.flip, backend=backend)


def _windows(board, program, edit):
    windows = list(_mode(0))
    first, flip = 0, None
    for j, p in enumerate(program):
        base = board.ticks[j]+PERIOD*(3*board.m+4)
        windows.extend(_mode(base))
        windows.append((base+39, -20, 8))
        for i in range(p.width):
            t, x = base+169+65*i, -80-30*i
            windows.extend(((t, x-1, 9), (t+3, x+2, 3), (t+4, x+3, 1)))
            if edit == (first+i, 1):
                flip = (t+3, x+2)
            elif edit == (first+i, 2):
                flip = (t+4, x+3)
        first += p.width
        windows.append((base+169+65*p.width, -80-30*p.width, 8))
        tick = board.ticks[j+1]
        t = tick-PERIOD-1010*p.legs
        windows.extend((u, site-101*p.legs, w) for u, site, w in _mode(t))
        windows.extend(_mode(tick))
    if edit is not None and flip is None:
        raise ValueError("select a global digit index and write 1 or 2")
    if len(board.ticks) == len(program)+2:
        windows.extend(_mode(board.ticks[-1]-PERIOD))
        windows.extend(_mode(board.ticks[-1]))
    if board.full:
        windows.extend(_mode(board.terminal))
    return windows, flip


def replay(program, state, *, marks=(), m=6, edit=None, full=True, rotate=False, backend="auto"):
    """Read one raw cone. An edit=(digit, 1 or 2) changes the first or
    second write at a position where the original first result is zero.
    Measurements include the changed value at the intervention tick.
    With rotate=True the station executes one final key 0 before
    reporting, so a final return of 2 triggers the detector.
    """
    program = tuple(program)
    wire = program+(0,) if rotate else program
    board = patch(wire, state, marks=marks, m=m, full=full, backend=backend)
    windows, flip = _windows(board, program, edit)
    words = iter(sample(board.row, windows, backend, flip=flip)[1])
    if _read(words)[0] != state:
        raise AssertionError("wrong initial state")
    out, index = [], 0
    for j, p in enumerate(program):
        if _read(words)[0] != state:
            raise AssertionError("guard changed the trit")
        if packed(next(words)) != PACKETS[LABEL[state]]:
            raise AssertionError("wrong entry packet")
        b, c = enables = (int(p.first[state]), int(p.second[state]))
        a = mid = y = 0
        changed = False
        for i in range(p.width):
            now = next(words)
            d = int(now[0])
            if packed(now[1:]) != PACKETS[PACKET[2*b+c]] or (int(now[4]), int(now[8])) != (b, c):
                raise AssertionError("wrong incoming borrow pair")
            f, center, right = map(int, next(words))
            if (f, center, right) != (d ^ b, 0, c):
                raise AssertionError("wrong intermediate word or local inputs")
            if edit in ((index, 1), (index, 2)):
                if f:
                    raise ValueError("the first written bit must be zero")
                changed = True
            f ^= int(edit == (index, 1))
            g = int(next(words))
            if g != f ^ c:
                raise AssertionError("second write does not use its actual left neighbor")
            g ^= int(edit == (index, 2))
            a |= d << i
            mid |= f << i
            y |= g << i
            b &= 1-d
            c = (1-c) if edit == (index, 2) else c & (1-f)
            index += 1
        if a != p.amount:
            raise AssertionError("wrong physical input")
        if not changed and (mid+enables[0] != a+(b << p.width) or y+enables[1] != mid+(c << p.width)):
            raise AssertionError("unbalanced words")
        if packed(next(words)) != PACKETS[PACKET[2*b+c]]:
            raise AssertionError("wrong final borrow pair")
        west, key = _read(words)
        final, _ = _read(words)
        if key != CODE[0] or (west+1) % 3 != final or final != p.route[2*b+c]:
            raise AssertionError("wrong routing or glide")
        out.append(Reading(p.width, board.ticks[j+1], state, enables, a, mid, y, (b, c), final))
        state = final
    if rotate:
        if _read(words) != (state, CODE[0]) or _read(words)[0] != (state+1) % 3:
            raise AssertionError("wrong reporting rotation")
    if full and _read(words)[1] != CODE[1]:
        raise AssertionError("missing final key")
    return Run(board, tuple(out), flip)


if __name__ == "__main__":
    script = limbs(11, 1)
    for state, edit in ((0, None), (2, None), (2, (5, 1))):
        run = replay(script, state, edit=edit)
        print(state, edit, run.word("middle"), run.word("output"), run.hits())
