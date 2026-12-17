#!/usr/bin/env python3
"""Two externally clocked counters in one evolving Rule 30 row."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.double_tape.overview.double_tape import _natural
from research.double_tape.probe_drive.double_tape_probe_drive import _digit, _step
from research.double_tape.probe_mirror.double_tape_probe_mirror import Reading, TICK, _Clock, _Widen


# Exercise both kinds of rollover and both sign changes.
DEMO = (("incX", 1), ("incY", 2), ("decX", 3, 5),
        ("decY", 4, 5), ("incX", 5), ("halt",))


@dataclass(frozen=True)
class State:
    pc: int
    k: int
    l: int
    row: Reading
    x_zero: bool
    y_zero: bool

    @property
    def counters(self):
        """An independent readout for checking a trace. Never used for control."""
        y, x = divmod(self.row.value, 8 << self.k)
        return x, y


@dataclass(frozen=True)
class Operation:
    before: State
    opcode: str
    pin_tick: int | None
    end: int

    @property
    def visits(self):
        return self.end-self.before.row.start


def _blank(clock, word, rays):
    return _digit(_step(word) >> clock.size, "fast") == 0 and all(
        not (word >> (j-clock.trace.start) & 1) for j in rays)


def _observe(clock, pc, k, l):
    first = clock.x
    row = clock.observe(k+l)
    x_zero = _blank(clock, first, row.taps[:k])
    r = 8 << k
    y_zero = (row.wait == 0 or row.period < row.wait+r) if row.plus else row.wait < r
    return State(pc, k, l, row, x_zero, y_zero)


def _reverse(clock, width):
    old = clock.observe(width)
    tick = TICK*clock.visits
    clock.trace.edits.append((tick, tick-1))
    clock.x ^= 1 << (clock.size+5)
    # The cone checker observes the site before changing it on this tick.
    index = len(clock.trace.reads)
    clock.observe(width)
    del clock.trace.reads[index]
    clock.advance(old.wait)
    return tick


def _shift(clock, post):
    """Grow the low field. Locate the enlarged zero and replay a timed interval."""
    row = post.row
    tail = row.period-row.wait
    clock.advance(tail)
    for _ in range(2*row.period):
        clock.trace.reads.append((TICK*clock.visits, clock.x))
        if _blank(clock, clock.x, row.taps):
            clock.advance(2*tail-(8 << post.k))
            return
        clock.advance(1)
    raise AssertionError("no enlarged zero")


def _act(clock, pc, k, l, instr, unedited):
    before = _observe(clock, pc, k, l)
    row = before.row
    c = row.period
    clock.advance(c-row.wait)
    op = instr[0]
    tick = None
    if op != "halt":
        plus = op.startswith("inc")
        x = op.endswith("X")
        zero = before.x_zero if x else before.y_zero
        if not plus and zero:
            pc = instr[2]
        else:
            pc = instr[1]
            stride = 1 if x else 8 << k
            if unedited and not plus:
                clock.advance(c-stride)
            else:
                if row.plus != plus:
                    tick = _reverse(clock, k+l)
                clock.advance(stride)
                post = _observe(clock, pc, k, l)
                if plus and x and post.x_zero:
                    _shift(clock, post)
                    k += 1
                elif plus and not x and post.y_zero:
                    clock.advance((2+post.row.extra)*c-post.row.wait)
                    l += 1
                else:
                    clock.advance(c-post.row.wait)

    action = Operation(before, op, tick, clock.visits)
    if not 2*c <= action.visits < 14*c or unedited and action.visits > 9*c:
        raise AssertionError("instruction outside time budget")
    clock.trace.transfers.append(action)
    return pc, k, l


def replay(program, x, y, steps, *, start=0, size=32, unedited=False):
    """Table entries are (incX/Y, next), (decX/Y, nonzero, zero), or (halt,)."""
    _natural(x, y, steps, start, size)
    arity = {"incX": 2, "incY": 2, "decX": 3, "decY": 3, "halt": 1}
    if not size or start >= len(program):
        raise ValueError("positive strip width and a valid starting label required")
    for instr in program:
        if not instr or len(instr) != arity.get(instr[0]):
            raise ValueError("invalid instruction")
        _natural(*instr[1:])
        if any(j >= len(program) for j in instr[1:]):
            raise ValueError("invalid branch label")
    while True:
        clock = _Clock(size)
        k = (x//8).bit_length()
        l = y.bit_length()
        pc = start
        clock.advance(x+(8 << k)*y)
        try:
            for _ in range(steps):
                pc, k, l = _act(clock, pc, k, l, program[pc], unedited)
            clock.trace.final = _observe(clock, pc, k, l)
            return clock.trace
        except _Widen:
            size *= 2


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--unedited", action="store_true")
    p.add_argument("--confirm", action="store_true")
    args = p.parse_args()
    trace = replay(DEMO, 7, 1, 5, unedited=args.unedited)
    for op in trace.transfers:
        state = op.before
        print("visit", state.row.start, "pair", state.counters, op.opcode,
              "duration", op.visits, "pin tick", op.pin_tick)
    print("last visit", trace.final.row.start, "pair", trace.final.counters, "pc", trace.final.pc)
    if args.confirm:
        print("full cone", trace.confirm())


if __name__ == "__main__":
    main()
