"""A single Rule 30 pulse reporting a complete two-counter successor."""
from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.two.column_machine.two_column_machine import _validate
from research.two.expand.two_expand import Instruction, State, decode, number
from research.two.expand_signal.two_expand_signal import GATES, MASK, PATTERN, SCALE, duet, ticks, window


class Strip(NamedTuple):
    period: str
    first: int
    last: int

    def commands(self):
        if self.first < 1 or self.last < self.first + 2:
            raise ValueError("the two dates need positive separation")
        length = 179 * self.first - 1
        prefix = (self.period * (length // len(self.period) + 1))[:length]
        return prefix + "F" + duet(177 * (self.last-self.first-1))


def radix(m):
    return 6*m + 1


def record(m, pc, instruction, n):
    """Install both possible destinations with an untested operand."""
    if n <= 0 or not 0 <= pc < m:
        raise ValueError("invalid source")
    op, a, b = instruction
    width = radix(m) * n
    if op == "decX":
        return Strip("F", 15*width + 6*a, 30*width + 6*b)
    if op == "decY":
        return Strip("SFS", 10*width + 6*a, 30*width + 6*b)
    if op == "incX":
        return Strip("S", 3*n, 12*width + 6*a)
    if op == "incY":
        return Strip("S", 3*n, 18*width + 6*a)
    if op == "halt":
        return Strip("S", 3*n, 6*width + 6*pc)
    raise ValueError("invalid operation")


def install(program, state, k=0):
    _validate(program)
    if not 0 <= state.pc < len(program):
        raise ValueError("unknown label")
    return record(len(program), state.pc, program[state.pc], number(state.x, state.y, k))


def read(m, t):
    packed, r = divmod(t, SCALE)
    n, pc = divmod(packed, radix(m))
    if r or pc >= m:
        raise ValueError("invalid stamp")
    x, y, k = decode(n)
    return State(pc, x, y), k


@lru_cache(maxsize=2048)
def _move(prefix, old, edit):
    """Step a physical command. Key includes every bit of the handoff word."""
    row = window(prefix) | (old << 384)
    if edit:
        row ^= 1 << 380
    duration = ticks(GATES[prefix[0]])
    hits = []
    for i in range(duration):
        if (row >> 183) & MASK == PATTERN:
            hits.append(i)
        row = (row << 1) ^ (row | (row >> 1))
    return duration, (row >> 384) & 8191, tuple(hits)


def replay(code, edit=None):
    """Return all hits plus the bit after the first shutdown hold."""
    if edit is not None and (not 0 <= edit < len(code) or code[edit] != "F"):
        raise ValueError("expected a flip command")
    code += "HH"
    port = 87
    time = 0
    hits = []
    for i in range(len(code)):
        dt, port, offsets = _move(code[i:i+3], port, edit == i)
        if offsets:
            hits.extend(time + offset for offset in offsets)
        time += dt
        if i == len(code)-2:
            handoff = port & 1
    return hits, handoff


def compressed(strip):
    """Skip only repeated silent windows with the identical incoming word.

    This evaluates the same segmented replay for enormous integer operands.
    The number of steps on the real orbit is unchanged.
    """
    if strip.first < 1 or strip.last < strip.first + 2:
        raise ValueError("invalid time slots")
    port, time, hits = 87, 0, []

    def move(window_code):
        nonlocal port, time
        dt, port, offsets = _move(window_code, port, False)
        hits.extend(time + offset for offset in offsets)
        time += dt

    def repeat(period, count, following):
        nonlocal time
        history = {}
        index = 0
        while index < count-2:
            key = (port, index % len(period))
            if key in history:
                i, t, previous_hits = history[key]
                if previous_hits == len(hits):
                    cycles = (count-2-index) // (index-i)
                    if cycles:
                        index += cycles * (index-i)
                        time += cycles * (time-t)
                        continue
            history[key] = index, time, len(hits)
            move("".join(period[(index+j) % len(period)] for j in range(3)))
            index += 1
        end = "".join(period[j % len(period)] for j in (count-2, count-1)) + following
        move(end[:3])
        move(end[1:])

    repeat(strip.period, 179*strip.first-1, "FF")
    move("FFH")
    move("FHH")
    repeat("H", 177*(strip.last-strip.first-1), "FF")
    repeat("F", 179, "HH")
    move("HH")
    handoff = port & 1
    move("H")
    return hits, handoff


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("op", choices=("incX", "incY", "decX", "decY", "halt"))
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    args = parser.parse_args()
    table = (Instruction(args.op, 1, 2), Instruction("halt"), Instruction("halt"))
    state = State(0, args.x, args.y)
    strip = install(table, state)
    events, bit = compressed(strip)
    print(f"pulse ticks {events}, handoff bit {bit}")
    if len(events) == 1:
        result, factors = read(len(table), events[0])
        print(f"label {result.pc}, X {result.x}, Y {result.y}, exponent of five {factors}")
