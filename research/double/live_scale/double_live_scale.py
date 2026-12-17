"""Growing two-counter transfers under a common stationary Rule 30 alarm."""

import argparse
from typing import NamedTuple

from research.double.live.double_live import seed
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two.halve.two_halve import STRIDE, WORD, data, levels


def stretch(p, m):
    """Capacity and maximum reload alone determine the physical layout."""
    if p < 0:
        raise ValueError("negative reload parameter")
    return (2*p+1)**levels(m)


def ruler(p, m):
    """Periodic marks on even-numbered passes. No input value is used."""
    s = stretch(p, m)
    cap = s*m
    return "".join("10" if not k%2 and (j//s) % (2 << k) == 1 << k else "00"
                   for k in range(levels(cap)) for j in range(cap+1))


def operand(p, m, n):
    s = stretch(p, m)
    return data(s*m, s*n)


def install(p, m, n, word=0):
    """The full finite patch, including all left-tail padding."""
    return seed(ruler(p, m), operand(p, m, n), word)


def _prefix(p, m, n, word, ticks):
    return _prefix_from_streams(ruler(p, m), operand(p, m, n), word, ticks)


def _prefix_from_streams(b, c, word, ticks):
    """Exactly the initial cone needed by observe through a bounded time.

    Only the western cells from -123-ticks through 0 can matter. Their
    inverse columns depend on the first 124+ticks levels of the input.
    Materializing just this prefix keeps the larger examples practical.
    """
    if word < 0:
        raise ValueError("expected a nonnegative right word")
    count = ticks+124
    timeline = (1 << count)-1
    for beads, delay in ((b, 57), (c, 59)):
        for i, bead in enumerate(beads):
            t = 64*i+delay
            if t >= count:
                break
            if bead == "1":
                timeline ^= 1 << t
    u, v = timeline, timeline ^ (timeline >> 1)
    west = []
    for _ in range(count):
        west.append("1" if u & 1 else "0")
        u, v = v, (v >> 1) ^ (u | v)
    return Row("".join(reversed(west))+f"{word:b}"[::-1], 1-count)


class Line(NamedTuple):
    advance: int
    fast: bool


FAST = (Line(0, True),)
SLOW = (Line(0, False),)


class PC(NamedTuple):
    label: str
    side: int = 0
    fast: bool = False
    phase: int = 0
    fresh: bool = True
    half: bool = False
    paid: int = 0


def start(table, q):
    if not 0 <= q < len(table) or any(not 0 <= a.advance < len(table) for a in table):
        raise ValueError("invalid finite control table or initial phase")
    return PC("test", fast=table[q].fast, phase=q)


class State(NamedTuple):
    pc: PC
    x: int
    y: int

    def step(self, p, table):
        """One ordinary instruction. Independent of physical scales and time."""
        pc, x, y = self
        if pc.label == "stop":
            return self
        if pc.label == "reject":
            return State(pc, x+1, y)
        a, b = (y, x) if pc.side else (x, y)
        if pc.label == "inc":
            b += 1
            if pc.paid == (2*p if pc.fast else 0):
                pc = PC("test", pc.side, pc.fast, table[pc.phase].advance, False)
            else:
                pc = pc._replace(paid=pc.paid+1)
        elif a:
            a -= 1
            pc = (PC("inc", pc.side, pc.fast, pc.phase) if pc.half
                  else pc._replace(half=True))
        else:
            if pc.half:
                pc = PC("reject" if pc.side else "stop")
            elif pc.fresh:
                pc = PC("reject")
            else:
                pc = PC("test", 1-pc.side, table[pc.phase].fast, pc.phase)
            return State(pc, x, y)
        return State(pc, b, a) if pc.side else State(pc, a, b)


def observe(p, m, table, q, row, ticks, backend="auto"):
    """Read the physical test on every debit and the word on every tick.

    The observer has the program and capacity. It tracks the pass number
    and how many completed passes chose fast credit. It has no access to
    n or to the values of the active and receiving registers.
    """
    if ticks < 0:
        raise ValueError("negative observation time")
    cap = stretch(p, m)*m
    period = STRIDE*(cap+1)
    pc = start(table, q)
    _, raw = sample(row, ((t, -123, 126) for t in range(ticks+1)), backend)
    due = k = growth = 0
    visits = []
    for t, cells in enumerate(raw):
        if (cells[-len(WORD):] == WORD) != (due == t and pc.label == "stop"):
            raise AssertionError(("unexpected literal alarm", t))
        if t != due:
            continue
        pulse = (cells[0] != cells[66]) if pc.label == "test" else None
        visits.append((t, pc, pulse))
        stride = STRIDE*(2*p+1)**(levels(m)-growth)*(1 << k)
        if pc.label in ("reject", "stop"):
            due = None
        elif pc.label == "inc":
            rate = 2*p+1 if pc.fast else 1
            if pc.paid+1 < rate:
                pc = pc._replace(paid=pc.paid+1)
                due = t+1
            else:
                pc = PC("test", pc.side, pc.fast, table[pc.phase].advance, False)
                due = t+stride-rate
        elif pulse:
            if pc.half:
                pc = PC("inc", pc.side, pc.fast, pc.phase)
                due = t+1
            else:
                pc = pc._replace(half=True)
                due = t+stride
        elif pc.half and not pc.side:
            pc, due = PC("stop"), t+59
        elif pc.half or pc.fresh:
            pc, due = PC("reject"), t+1
        else:
            k += 1
            growth += int(pc.fast)
            pc = PC("test", 1-pc.side, table[pc.phase].fast, pc.phase)
            due = k*period
    return visits


def replay(p, m, n, *, table=FAST, q=0, word=0, ticks=None, backend="auto"):
    """Cross-check the physical observer against independent register semantics."""
    cap = stretch(p, m)*m
    if ticks is None:
        ticks = STRIDE*(cap+1)*levels(m)
    if ticks < 0:
        raise ValueError("negative observation time")
    row = _prefix(p, m, n, word, ticks)
    state = State(start(table, q), n, 0)
    visits = []
    for t, pc, pulse in observe(p, m, table, q, row, ticks, backend):
        if pc != state.pc:
            raise AssertionError(("control", t, state, pc))
        if pulse is not None and pulse != ((state.y if pc.side else state.x) > 0):
            raise AssertionError(("operand", t, state, pulse))
        visits.append((t, state))
        state = state.step(p, table)
    return visits


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("--capacity", type=int)
    parser.add_argument("--p", type=int, default=1)
    parser.add_argument("--ticks", type=int)
    args = parser.parse_args()
    for tick, state in replay(args.p, args.n if args.capacity is None else args.capacity,
                              args.n, ticks=args.ticks):
        print(tick, state)
