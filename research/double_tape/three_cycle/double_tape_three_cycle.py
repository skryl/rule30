"""Stationary trit instructions with physical base-four debit and return."""

from dataclasses import dataclass
from functools import lru_cache

from research.double_relay.guard.double_relay_guard import _back, _dense, _drive
from research.double_tape.overview.double_tape import _natural
from research.double_tape.socket_add.double_tape_socket_add import HANDOFF, LOW
from research.double_tape.three.double_tape_three import CODE, EDGE, LATER, LEAD, NEXT, PERIOD, RAW, install
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.two_feedback.five.two_feedback_five import PACKETS, SLOTS, evaluate
from research.two.five_maps.two_five_maps import codes, compile_map
from research.two.five_pass.two_five_pass import READER, RESULT, WORDS
from research.two.five_rearm.two_five_rearm import Command, compile_program

LABEL = (0, 4, 3)
EXPAND = (383901, 143869, 316058)
RELEASE = (416247, 366066, 157879)


def _supply(target, backend):
    data = _back(target, PERIOD, EDGE, backend) + LEAD + f"{307:010b}"[::-1]
    return _dense(EXPAND, data, backend)


@dataclass(frozen=True)
class Debit:
    """k+1 low digits, one zero spacer and one high digit.

    The optional five-state query word runs before the mask. Each set
    mask bit preserves the amount. Every other state enables subtraction.
    """

    k: int
    lo: int
    hi: int
    mask: int = 1
    dispatch: tuple[int, ...] = (1, 2, 2, 2, 2)
    count: int = 0
    queries: tuple[int, ...] = ()

    def __post_init__(self):
        _natural(self.k, self.lo, self.hi, self.mask, self.count)
        if self.lo >= 4**(self.k+1) or self.hi >= 4 or self.mask >= 32:
            raise ValueError("expected k+1 low digits, one high digit and a five-bit mask")
        object.__setattr__(self, "dispatch", tuple(self.dispatch))
        object.__setattr__(self, "queries", tuple(self.queries))
        if len(self.dispatch) != 5 or any(t not in (0, 1, 2) for t in self.dispatch):
            raise ValueError("expected five output trits")
        if any(q not in (0, 1) for q in self.queries):
            raise ValueError("expected binary queries")

    @property
    def cost(self):
        return 3*len(self.queries)

    @property
    def tuned(self):
        return max(self.count, (8*self.k+6*self.cost-381+12927)//12928)

    @property
    def pad(self):
        return 381+12928*self.tuned-8*self.k-6*self.cost

    @property
    def period(self):
        return 7153+142208*self.tuned+7*self.cost

    @property
    def debit(self):
        return Command(self.tuned, self.k+2, self.lo+4**(self.k+2)*self.hi)

    def load(self, target="", backend="auto"):
        route = tuple(codes(compile_map(tuple(LABEL[t] for t in self.dispatch))))
        data = _dense(route, _supply(target, backend), backend)
        data = compile_program((self.debit,), _dense(READER, data, backend), backend)
        if self.pad:
            data = _back(data, self.pad, "0", backend) + "0"*(2*self.pad)
        data = _drive(self.mask, data, backend)
        program = tuple(op for b in self.queries for op in SLOTS[b])
        result = _dense(RELEASE, _dense(program, data, backend), backend)
        if len(result) != len(target)+self.period:
            raise AssertionError("incorrect stationary debit width")
        return result


@lru_cache(maxsize=16)
def _compile(program, backend):
    lower = ""
    for p in reversed(program):
        if isinstance(p, Debit):
            lower = p.load(lower, backend)
        elif p in (0, 1, 2):
            lower = _back(lower, PERIOD, EDGE, backend) + LEAD + f"{CODE[p]:026b}"[::-1]
        else:
            raise ValueError("expected trit keys or debit instructions")
    return lower


def tape(program, backend="auto"):
    """Common left tape for all three inputs and every later outcome."""
    return _compile(tuple(program), backend)


@dataclass(frozen=True)
class Write:
    decided: int
    issued: int
    trigger: int
    opened: int
    closed: int
    raw: int
    packet: int


@dataclass(frozen=True)
class Return:
    tick: int
    before: int
    after: int
    write: Write | None


def _mode(t):
    return ((t, -28, 48), (t+9, 7, 4), (t+18, 16, 6))


def _windows(program, edit):
    tick, flip = 0, None
    windows = list(_mode(tick))
    for j, p in enumerate(program):
        if isinstance(p, Debit):
            d = p.debit
            issue = tick+171+13*p.cost
            t, site = issue+p.pad, -78-6*p.cost-p.pad
            base = site-d.pin+d.opening
            windows.extend(((tick+39, -20, 8), (issue-132, -20-6*p.cost, 8),
                            (issue, site+p.pad, 2), (t, site, 2),
                            (t+d.opening, base+182, 2),
                            (t+d.opening+5911, base+5911+200, 1),
                            (t+d.opening+5922, base+5922+182, 2)))
            for i in range(1, d.k+1):
                u, x = t+d.opening+HANDOFF+8*i, base+HANDOFF+LOW-8*i
                windows.extend(((u-8, x-8, 7), (u, x, 7)))
            tick += p.period
            if (u, x) != (tick-612, 78):
                raise AssertionError("incorrect return address")
            windows.extend(((tick-612, 78, 9), (tick-573, 60, 8), (tick-443, 0, 8)))
            if j == edit:
                flip = (tick-612, 84)
        else:
            tick += PERIOD
        windows.extend(_mode(tick))
    return windows, flip


def _read(words):
    block, one, two = next(words), next(words), next(words)
    now = block[26:]
    q = 0 if now[0] == "0" else 1+int(now[9])
    if packed(now[:2+10*q]) != RAW[q] or packed((now[:2], one, two)[q]) != LATER[q]:
        raise AssertionError("wrong trit mode")
    return q, packed(block[:26])


def _write(words, p, state, edited):
    def digit(word):
        return int(word[6])+2*int(word[3])

    label = PACKETS.index(packed(next(words)))
    decided = PACKETS.index(packed(next(words)))
    if label != LABEL[state] or decided != evaluate(p.queries, label):
        raise AssertionError("incorrect query device")
    issued, guard = next(words)
    if guard != "1" or next(words) != issued+"1" or int(issued) != p.mask >> decided & 1:
        raise AssertionError("incorrect mask or delay")
    opened = 3-int(next(words), 2)
    trigger = int(next(words))
    closed = 3-int(next(words), 2)
    for i in range(1, p.debit.k+1):
        opened += digit(next(words))*4**i
        closed += digit(next(words))*4**i
    raw = packed(next(words))
    packet = PACKETS.index(packed(next(words)))
    index = 2*p.hi+int(p.lo == 0 and trigger)
    if (trigger == int(issued) or opened != p.debit.a or raw != WORDS[index]
            or closed+trigger != opened+(raw & 1)*4**(p.k+3)):
        raise AssertionError("incorrect physical debit")
    if packet != RESULT[index ^ int(edited)]:
        raise AssertionError("incorrect written packet")
    if PACKETS.index(packed(next(words))) != LABEL[p.dispatch[packet]]:
        raise AssertionError("incorrect output route")
    return Write(decided, int(issued), trigger, opened, closed, raw, packet)


def replay(program, state=0, *, left="0", right="0", edit=None, backend="auto"):
    """One physical cone. An optional instruction index toggles x=84 after
    measuring its written digit. The remaining tape and row stay intact.
    """
    program = tuple(program)
    if edit is not None:
        _natural(edit)
        if edit >= len(program) or not isinstance(program[edit], Debit) or program[edit].hi != 1:
            raise ValueError("choose a debit with high digit one")
    row = install(tape(program, backend), state, left, right)
    windows, flip = _windows(program, edit)
    words = iter(sample(row, windows, backend, flip=flip)[1])
    q, code = _read(words)
    if q != state:
        raise AssertionError("wrong initial trit")
    result, tick = [], 0
    for j, p in enumerate(program):
        if isinstance(p, Debit):
            tick += p.period
            write = _write(words, p, q, j == edit)
            expected = p.dispatch[write.packet]
        else:
            if code != CODE[p]:
                raise AssertionError("wrong key")
            tick += PERIOD
            write = None
            expected = NEXT[p][q]
        after, code = _read(words)
        if after != expected:
            raise AssertionError("wrong stationary return")
        result.append(Return(tick, q, after, write))
        q = after
    return tuple(result)


if __name__ == "__main__":
    script = (Debit(0, 0, 1), 0, Debit(12, 0, 1), 0, Debit(47, 0, 1), 0)
    for event in replay(script):
        print(event)
