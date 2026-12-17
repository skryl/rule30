"""One interleaved binary scan selected by the live trit at the station."""

from dataclasses import dataclass

from research.double_relay.guard.double_relay_guard import _dense
from research.double_tape.overview.double_tape import _natural
from research.double_tape.three.double_tape_three import CODE, PERIOD, install
from research.double_tape.three_borrow.double_tape_three_borrow import Borrow, CLOCK, _key, _map, patch, tape
from research.double_tape.three_cycle.double_tape_three_cycle import LABEL, RELEASE, _mode, _read, _supply
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.two_feedback.five.two_feedback_five import PACKETS

LITERAL = (438849, 176705)
FINISH = (CLOCK, 145803, CLOCK)


def _label(selected, borrow):
    return (2 + 2*borrow) if selected else borrow


@dataclass(frozen=True)
class Pick:
    """Width counts pairs. The active trit selects X for 1 and Y for 2.

    Enable follows that order. Each route contains two trits for X then
    two for Y, clear borrow followed by set borrow. The default exchanges
    the labels exactly on underflow. Continuation from halt uses Y.
    """

    width: int
    x: int
    y: int
    enable: tuple[bool, bool] = (True, True)
    route: tuple[int, ...] = (1, 2, 2, 1)

    def __post_init__(self):
        _natural(self.x, self.y)
        check = Borrow(self.width, max(self.x, self.y), self.enable, self.route)
        object.__setattr__(self, "enable", check.enable)
        object.__setattr__(self, "route", check.route)

    @property
    def blocks(self):
        return (8*self.width-44+100)//101

    @property
    def legs(self):
        return 4+6*self.blocks

    @property
    def pad(self):
        return 44+101*self.blocks-8*self.width

    @property
    def period(self):
        return 5758+7373*self.blocks

    def commands(self):
        def enter(s):
            return _label(s == 4, int(self.enable[int(s != 4)]))
        yield from _map(map(enter, range(5)))
        for i in range(self.width):
            for amount in (self.x, self.y):
                yield LITERAL[(amount >> i) & 1]
                yield from FINISH

    def _decoder(self, s):
        before = (s-self.pad) % 5
        bank = int(before not in (2, 4))
        borrow = int(before in (1, 4))
        return LABEL[(self.route[2*bank + borrow]-1) % 3]

    def load(self, target="", backend="auto"):
        tail = _key(target, 0, self.legs, backend)
        lower = _supply(tail, backend)
        stream = RELEASE + tuple(self.commands()) + (CLOCK,)*self.pad
        stream += _map(map(self._decoder, range(5)))
        data = _dense(stream, lower, backend)
        if len(data) != len(target)+self.period:
            raise AssertionError("unbalanced glide")
        return data


@dataclass(frozen=True)
class Reading:
    tick: int
    state: int
    enabled: int
    opened: tuple[int, int]
    written: tuple[int, int]
    borrow: int
    packet: int
    after: int


def _windows(program, guard, edit):
    windows = list(_mode(0))
    tick, flip = 0, None
    for j, p in enumerate(program):
        if guard is not None:
            tick += PERIOD*(3*guard+2)
            windows.extend(_mode(tick))
        windows.append((tick+39, -20, 8))
        for i in range(2*p.width):
            t, x = tick+169+52*i, -80-24*i
            windows.extend(((t, x-1, 9), (t+3, x+2, 1), (t+4, x+1, 1)))
            if edit == (j, i//2, 1+i % 2):
                if (p.x, p.y)[i % 2] >> (i//2) & 1:
                    raise ValueError("select a zero input digit")
                flip = (t+4, x+1)
        windows.append((tick+169+104*p.width, -80-48*p.width, 8))
        tick += p.period
        t = tick-PERIOD-1010*p.legs
        windows.extend((u, site-101*p.legs, w) for u, site, w in _mode(t))
        windows.extend(_mode(tick))
    if edit is not None and flip is None:
        raise ValueError("invalid instruction, digit or bank")
    return windows, flip


def replay(program, state=1, *, guard=None, edit=None, left="0", right="0", backend="auto"):
    """Execute a raw Rule 30 cone and check both banks.

    An optional edit=(instruction, digit, bank) flips only the written
    difference four ticks after the corresponding read. Bank is 1 for X
    and 2 for Y. The changed site is sampled before the edit.
    """
    program = tuple(program)
    windows, flip = _windows(program, guard, edit)
    row = install(tape(program, guard=guard, backend=backend), state, left, right)
    words = iter(sample(row, windows, backend, flip=flip)[1])
    if _read(words)[0] != state:
        raise AssertionError("wrong initial trit")
    result, tick = [], 0
    for j, p in enumerate(program):
        if guard is not None:
            tick += PERIOD*(3*guard+2)
            if _read(words)[0] != state:
                raise AssertionError("wrong guard result")
        if PACKETS.index(packed(next(words))) != LABEL[state]:
            raise AssertionError("wrong entry packet")
        selected = state == 1
        enabled = b = int(p.enable[int(not selected)])
        before, after = [0, 0], [0, 0]
        for i in range(p.width):
            for k in range(2):
                word = next(words)
                if (int(word[5]) != selected or int(word[8]) != b or
                        packed(word[1:]) != PACKETS[_label(selected, b)]):
                    raise AssertionError("wrong selector or borrow")
                d = 1-int(word[0])
                raw, later = int(next(words)), int(next(words))
                if raw != d ^ (selected & b) or later != raw:
                    raise AssertionError("wrong difference bits")
                before[k] |= d << i
                after[k] |= raw << i
                if edit == (j, i, 1+k):
                    selected, b = False, 1-raw
                else:
                    b &= 1-(selected & d)
                    selected = not selected
        if tuple(before) != (p.x, p.y):
            raise AssertionError("incorrect physical operands")
        if edit is None or j != edit[0]:
            k = int(not selected)
            if after[k]+enabled != before[k]+(b << p.width) or after[1-k] != before[1-k]:
                raise AssertionError("unbalanced subtraction or changed inactive bank")
        packet = PACKETS.index(packed(next(words)))
        if packet != _label(selected, b):
            raise AssertionError("wrong outgoing borrow or label")
        new = p.route[2*int(not selected)+b]
        west, key = _read(words)
        final, _ = _read(words)
        if key != CODE[0] or (west+1) % 3 != final or final != new:
            raise AssertionError("wrong route or extended return")
        tick += p.period
        result.append(Reading(tick, state, enabled, tuple(before), tuple(after), b, packet, final))
        state = final
    return tuple(result)


if __name__ == "__main__":
    script = (Pick(5, 0, 7), Pick(6, 37, 43))
    for edit in (None, (0, 2, 1)):
        print(edit, replay(script, edit=edit))
