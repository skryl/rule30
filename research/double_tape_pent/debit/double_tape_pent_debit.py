"""Live remote command → literal debit → next command, all on one Rule 30 orbit."""
from dataclasses import dataclass

from research.double_tape.overview.double_tape import _natural
from research.double_tape_pent.overview.double_tape_pent import DECODE, RAW, WIDTH
from research.double_tape_pent.arithmetic.double_tape_pent_arithmetic import gate
from research.double_tape_pent.rewrite.double_tape_pent_rewrite import CODES, Pass
from research.double_tape_pent.rewrite_report.double_tape_pent_rewrite_report import patch
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.two_feedback.five.two_feedback_five import PACKETS


def bank(value, plan=None, *, digit=0):
    """Low first. Each (width, gap) gives a block of an even number of bits."""
    _natural(value)
    if digit not in (0, 1):
        raise ValueError("expected a binary command")
    if plan is None:
        width = max(2, 2*((value.bit_length()+1)//2))
        plan = [(12, 142)]*(width//12)+([(width % 12, 142)] if width % 12 else [])
    program = []
    for width, gap in plan:
        _natural(width, gap)
        if not width or width % 2:
            raise ValueError("each block needs a positive even width")
        commands = tuple(c for i in range(width) for c in gate(2, (value >> i) & 1))
        program.append(Pass(gap, int(digit) if not program else 0, commands))
        value >>= width
    if value or not program:
        raise ValueError("the value must fit a nonempty bank")
    return tuple(program)


@dataclass(frozen=True)
class Reading:
    tick: int
    signal: int
    pending: int
    command: int
    width: int
    source: int
    updated: int
    packets: tuple[int, ...]
    returned: int


@dataclass(frozen=True)
class Run:
    x: tuple[Reading, ...]
    y: tuple[Reading, ...]
    flip: tuple[int, int] | None

    @property
    def armed(self):
        return not self.y[0].command

    @property
    def hit(self):
        return self.y[-1].returned == 0


def _inputs(program, starts, edit):
    windows, flip = [], None
    for index, (op, tick) in enumerate(zip(program, starts)):
        k = op.distance
        windows.extend(((tick, -4-2*k, 4+2*k), (tick+k, -4-k, 4),
                        (tick+op.date, op.site-18, 19)))
        if edit == (index, 0):
            flip = tick+op.date, op.site
        t, x = tick+k+66, -32-k
        windows.append((t, x, 8))
        for i in range(len(op.commands)//5):
            windows.append((t+26, x-13, 1))
            for r in range(4):
                windows.append((t+29+r, x-10+r, 3 if r < 3 else 1))
                if i == 1 and edit == (index, r+1):
                    flip = t+29+r, x-10+r
            t, x = t+65, x-30
            windows.append((t, x, 8))
        windows.append((tick+op.period, -2, 22))
    return windows, flip


def _read(words, op, tick, signal, edit):
    first, near, raw = next(words), next(words), packed(next(words))
    if (first != str(op.digit)+(2*op.distance+1)*"0"+f"{signal}1"
            or near != f"{op.digit}0{signal}1"
            or raw != CODES[0]+((op.digit ^ signal) << 18)):
        raise AssertionError("incorrect travelling inputs or physical command")
    command = (raw >> 18) ^ (edit == 0)
    states = [PACKETS.index(packed(next(words)))]
    if states[0] != 2+command:
        raise AssertionError("the packet did not issue the written command")
    width = len(op.commands)//5
    source = updated = 0
    for i in range(width):
        d = int(next(words))
        source |= d << i
        if op.commands[5*i:5*i+5] != gate(2, d):
            raise AssertionError("literal changed")
        for r in range(4):
            triple = next(words)
            bit = int(triple[0])
            if r and bit != predicted:
                raise AssertionError("the consecutive writes are disconnected")
            if i == 1 and edit == r+1:
                bit ^= 1
            if r < 3:
                predicted = bit ^ (int(triple[1]) | int(triple[2]))
        updated |= bit << i
        q = states[-1]
        states.append(PACKETS.index(packed(next(words))))
        if i == 1 and edit:
            if states[-1] != (3 if edit == 1 else 4):
                raise AssertionError("incorrect packet after data edit")
        elif bit != d ^ (q != 3) or states[-1] != (3 if d or q == 3 else 6-q):
            raise AssertionError("incorrect physical debit or borrow")
    returned = DECODE[states[-1]]
    if packed(next(words)[:WIDTH[returned]]) != RAW[returned]:
        raise AssertionError("station handoff failed")
    return Reading(tick, signal, op.digit, command, width, source, updated, tuple(states), returned)


def readings(row, program, starts, *, edit=None, initial=0, backend="auto"):
    """Read the actual commands, literals, consecutive writes, packets and returns."""
    windows, flip = _inputs(program, starts, edit)
    if edit is not None and flip is None:
        raise ValueError("missing intervention site")
    words = iter(sample(row, windows, backend, flip=flip)[1])
    signal = initial
    result = []
    for index, (op, tick) in enumerate(zip(program, starts)):
        change = edit[1] if edit is not None and edit[0] == index else None
        r = _read(words, op, tick, signal, change)
        signal = int(r.returned != 0)
        result.append(r)
    return tuple(result), flip


def report(x, y, *, positive=True, left=None, right=None, edit=None, full=True, backend="auto"):
    """Test X and conditionally debit Y. Return (terminal patch, sampled run).

    Choose edit="command" to flip only the first written Y command or
    edit=(i,r) to flip write 1..4 of the high digit of block i in X=0.
    In both cases the initial patch is identical to the unedited one.
    """
    a, b = bank(x, left), bank(y, right, digit=positive)
    if edit == "command":
        edit = len(a), 0
    elif edit is not None:
        i, r = edit
        if x or i not in range(len(a)) or r not in range(1, 5) or len(a[i].commands) != 10:
            raise ValueError("expected a zero X, two-bit X block and write in 1..4")
    p = patch(a+b, 0, full=full, backend=backend)
    rows, flip = readings(p.row, a+b, p.ticks, edit=edit, backend=backend)
    return p, Run(rows[:len(a)], rows[len(a):], flip)


if __name__ == "__main__":
    for change in (None, "command", (0, 4)):
        p, result = report(0, 0, left=[(2, 142), (2, 151)], edit=change)
        print(result, p.hits(flip=result.flip))
