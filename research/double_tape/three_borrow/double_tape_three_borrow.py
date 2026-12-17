"""Read-once binary subtraction preserving two active trit labels."""

from dataclasses import dataclass
from functools import lru_cache

from research.compass.overview.compass import stock
from research.double_relay.guard.double_relay_guard import _back, _dense
from research.double_tape.overview.double_tape import _natural
from research.double_tape.three.double_tape_three import CODE, EDGE, LEAD, PERIOD, install
from research.double_tape.three_cycle.double_tape_three_cycle import LABEL, RELEASE, _mode, _read, _supply
from research.double_tape.three_signal.double_tape_three_signal import Patch, marker
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two.five_maps.two_five_maps import codes, compile_map

LITERAL = (435046, 172902)
CLOCK = 140453


def _map(table):
    return tuple(codes(compile_map(tuple(table))))


def _key(target, k, n, backend):
    """The ordinary 404 ticks plus n whole eastward extensions."""
    lower = _back(target, PERIOD+1010*n, EDGE, backend)
    return lower + "".join(str(stock(i)) for i in range(-406-909*n, -406)) + LEAD + f"{CODE[k]:026b}"[::-1]


def _guard(target, m, backend):
    for k in reversed(marker(m)):
        target = _key(target, k, 0, backend)
    return target


def _label(state, borrow):
    return 3-state+2*borrow


@dataclass(frozen=True)
class Borrow:
    """A base-two amount and an independent four-entry control table.

    States 1 and 2 index enable. Each state has two consecutive route
    entries, no borrow first. State 0 denotes halt. The physical decoder
    treats any continuation from halt as state 2.
    """

    width: int
    amount: int
    enable: tuple[bool, bool] = (True, True)
    route: tuple[int, ...] = (1, 2, 2, 1)

    def __post_init__(self):
        _natural(self.width, self.amount)
        object.__setattr__(self, "enable", tuple(self.enable))
        object.__setattr__(self, "route", tuple(self.route))
        if self.amount.bit_length() > self.width:
            raise ValueError("operand does not fit in the given width")
        if len(self.enable) != 2 or any(x not in (0, 1) for x in self.enable):
            raise ValueError("expected two Boolean choices")
        if len(self.route) != 4 or any(s not in (0, 1, 2) for s in self.route):
            raise ValueError("expected four trits")

    @property
    def blocks(self):
        return (4*self.width-44+100)//101

    @property
    def legs(self):
        return 4+6*self.blocks

    @property
    def pad(self):
        return 44+101*self.blocks-4*self.width

    @property
    def period(self):
        return 5758+7373*self.blocks

    def commands(self):
        # Two independent enables are compiled for all packet states.
        def enter(s):
            state = 1 if s == 4 else 2
            return _label(state, self.enable[state-1])
        yield from _map(map(enter, range(5)))
        for i in range(self.width):
            yield LITERAL[(self.amount >> i) & 1]
            yield from (CLOCK,)*3

    def _decoder(self, s):
        # Undo the packet clock and compensate the final ternary rotation.
        before = (s-self.pad) % 5
        state = 1 if before in (2, 4) else 2
        answer = self.route[2*(state-1)+int(before >= 3)]
        return LABEL[(answer-1) % 3]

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
    opened: int
    written: int
    borrow: int
    packet: int
    after: int


@lru_cache(maxsize=8)
def _compile(program, guard, backend):
    if guard is None:
        data = ""
    else:
        _natural(guard)
        if any(p.period+807 > 1212*guard for p in program):
            raise ValueError("guard cannot cover this duration")
        data = _guard("", guard, backend)
    for p in reversed(program):
        data = p.load(data, backend)
        if guard is not None:
            data = _guard(_key(data, 1, 0, backend), guard, backend)
    return data


def tape(program, *, guard=None, backend="auto"):
    """One initial tape without state, flag, route outcome or borrow input."""
    return _compile(tuple(program), guard, backend)


def patch(program, state, guard, *, left="0", right="0", backend="auto"):
    program = tuple(program)
    lower = tape(program, guard=guard, backend=backend)
    dates = [0]
    for p in program:
        dates.append(dates[-1]+p.period+PERIOD*(3*guard+2))
    return Patch(install(lower, state, left, right), tuple(dates), guard)


def _windows(program, guard, edit):
    windows = list(_mode(0))
    tick, flip = 0, None
    for j, p in enumerate(program):
        if guard is not None:
            tick += PERIOD*(3*guard+2)
            windows.extend(_mode(tick))
        windows.append((tick+39, -20, 8))
        for i in range(p.width):
            t, x = tick+169+52*i, -80-24*i
            windows.extend(((t, x-1, 9), (t+3, x+2, 1), (t+4, x+1, 1)))
            if edit == (j, i):
                if p.amount >> i & 1:
                    raise ValueError("select a zero input digit")
                flip = (t+4, x+1)
        windows.append((tick+169+52*p.width, -80-24*p.width, 8))
        tick += p.period
        # The trit has arrived west of the origin and is about to glide.
        west = -101*p.legs
        t = tick-PERIOD-1010*p.legs
        windows.extend((u, site+west, w) for u, site, w in _mode(t))
        windows.extend(_mode(tick))
    if edit is not None and flip is None:
        raise ValueError("invalid instruction or digit")
    return windows, flip


def replay(program, state=1, *, guard=None, edit=None, left="0", right="0", backend="auto"):
    """Read one Rule 30 cone. edit=(instruction,digit) toggles the written bit
    four ticks after the input digit. The toggled tick is sampled first.
    """
    program = tuple(program)
    row = install(tape(program, guard=guard, backend=backend), state, left, right)
    windows, flip = _windows(program, guard, edit)
    words = iter(sample(row, windows, backend, flip=flip)[1])
    if _read(words)[0] != state:
        raise AssertionError("wrong initial state")
    result, tick = [], 0
    for j, p in enumerate(program):
        if guard is not None:
            tick += PERIOD*(3*guard+2)
            if _read(words)[0] != state:
                raise AssertionError("wrong guard result")
        if PACKETS.index(packed(next(words))) != LABEL[state]:
            raise AssertionError("wrong entry packet")
        active = state or 2
        enabled = b = int(p.enable[active-1])
        before = after = 0
        for i in range(p.width):
            word = next(words)
            if packed(word[1:]) != PACKETS[_label(active, b)] or int(word[4]) == b:
                raise AssertionError("wrong incoming borrow or label")
            d = 1-int(word[0])
            raw, later = int(next(words)), int(next(words))
            if raw != d ^ b or later != raw:
                raise AssertionError("wrong difference bits")
            before |= d << i
            after |= raw << i
            b = (b & (1-d)) ^ int((j, i) == edit)
        if before != p.amount:
            raise AssertionError("incorrect physical operand")
        if (edit is None or j != edit[0]) and after+enabled != before+(b << p.width):
            raise AssertionError("unbalanced subtraction")
        packet = PACKETS.index(packed(next(words)))
        if packet != _label(active, b):
            raise AssertionError("wrong outgoing borrow or lost label")
        new = p.route[2*(active-1)+b]
        west, key = _read(words)
        final, _ = _read(words)
        if key != CODE[0] or (west+1) % 3 != final or final != new:
            raise AssertionError("wrong routing or extended return")
        tick += p.period
        result.append(Reading(tick, state, enabled, before, after, b, packet, final))
        state = final
    return tuple(result)


if __name__ == "__main__":
    script = (Borrow(11, 0), Borrow(12, 327, (True, False), (1, 1, 2, 2)))
    print(replay(script))
    print(replay(script, edit=(0, 7)))
