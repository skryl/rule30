"""Physical dispatch between growing Rule 30 counter transfers."""

import argparse
from dataclasses import dataclass

from research.double.live_scale import double_live_scale as sc
from research.double.live.double_live import seed
from research.general.orbits.orbits import sample
from research.two.halve.two_halve import STRIDE, WORD, levels


@dataclass(frozen=True)
class Code:
    credit: int
    initial: int
    fast: tuple
    reload: tuple
    accept: tuple

    def __post_init__(self):
        n = len(self.fast)
        if self.credit < 3 or not self.credit % 2:
            raise ValueError("fast credit must be odd and at least three")
        if not 0 <= self.initial < n or len(self.reload) != n or len(self.accept) != n:
            raise ValueError("invalid state count or initial state")
        if not self.modulus or any(len(r) != self.modulus for r in self.reload+self.accept):
            raise ValueError("all residue tables need the same positive width")
        if any(not 0 <= q < n for r in self.reload for q in r):
            raise ValueError("invalid transfer target")

    @property
    def modulus(self):
        return len(self.reload[0])

    @property
    def power(self):
        return self.credit//2

    def reserve(self, m):
        if m < 0:
            raise ValueError("negative capacity")
        return max(m+1, len(self.fast))


SEVEN = Code(3, 0, (False, True),
             (tuple(int(i != 3) for i in range(7)),)*2,
             (tuple(i == 0 for i in range(7)),)*2)


def maps(code):
    """One finite map per pass, independent of capacity and operand."""
    width = 2*code.modulus
    atlas = ((1, code.initial),)*width
    while True:
        yield atlas
        next_map = []
        for i in range(width):
            w, q = atlas[2*i % width]
            factor = w*(code.credit if code.fast[q] else 1) % width
            next_map.append((factor, code.reload[q][w*i % code.modulus]))
        atlas = tuple(next_map)


def decision(code, atlas, i):
    w, q = atlas[i]
    r = w*i % (2*code.modulus)//2
    target = code.reload[q][r]
    return (code.accept[q][r] if i % 2 else code.fast[target]), target


def ruler(code, m):
    """Produce one dyadic veto and a control stripe per grid position."""
    height = code.reserve(m)
    s = sc.stretch(code.power, height)
    cap = s*height
    out = []
    tables = maps(code)
    for k in range(levels(cap)):
        atlas = next(tables)
        for j in range(cap+1):
            x, off = divmod(j, s)
            gate, target = decision(code, atlas, (x >> k) % (2*code.modulus))
            high = (off == target+1) if off else gate
            out.append("1" if high else "0")
            out.append("0" if x % (2 << k) == 1 << k else "1")
    return "".join(out)


def operand(code, m, n):
    if not 0 <= n <= m:
        raise ValueError("operand outside capacity")
    return sc.operand(code.power, code.reserve(m), n)


def install(code, m, n, word=0):
    return seed(ruler(code, m), operand(code, m, n), word)


def start(code):
    return sc.PC("test", fast=code.fast[code.initial], phase=code.initial*code.modulus)


def table(code):
    return tuple(sc.Line(q*code.modulus+(i+1) % code.modulus, fast)
                 for q, fast in enumerate(code.fast) for i in range(code.modulus))


def advance(code, state, lines=None):
    """Independent two-register instruction semantics."""
    pc, x, y = state
    if pc.label != "test" or (y if pc.side else x):
        return state.step(code.power, table(code) if lines is None else lines)
    q, residue = divmod(pc.phase, code.modulus)
    if pc.half:
        pc = sc.PC("stop" if code.accept[q][residue] else "reject")
    elif pc.fresh:
        pc = sc.PC("reject")
    else:
        q = code.reload[q][residue]
        pc = sc.PC("test", 1-pc.side, code.fast[q], q*code.modulus)
    return sc.State(pc, x, y)


def observe(code, m, row, ticks, backend="auto"):
    """Decode an uninterrupted orbit without n or any branch tables.

    Only the credit, controller dimensions, initial key and initial rate
    are used. All later rates, keys and exit decisions come from site 1.
    """
    if ticks < 0:
        raise ValueError("negative observation time")
    height = code.reserve(m)
    cap = sc.stretch(code.power, height)*height
    period = STRIDE*(cap+1)
    pc = start(code)
    _, raw = sample(row, ((t, -123, 126) for t in range(ticks+1)), backend)
    due = k = growth = 0
    pending = None
    visits = []
    for t, cells in enumerate(raw):
        if (cells[-len(WORD):] == WORD) != (due == t and pc.label == "stop"):
            raise AssertionError(("unexpected literal alarm", t))
        if t == pending:
            gate = cells[124] == "1"
            pending = None
            if pc.half:
                pc, due = sc.PC("stop" if gate else "reject"), t+1
                continue
            width = len(code.fast)
            if t+STRIDE*width > ticks:
                continue
            keys = [i for i in range(width) if raw[t+STRIDE*(i+1)][124] == "1"]
            if len(keys) != 1:
                raise AssertionError(("expected one lit key", t, keys))
            growth += int(pc.fast)
            k += 1
            pc = sc.PC("test", 1-pc.side, gate, keys[0]*code.modulus)
            due = k*period
            if due <= t+STRIDE*width:
                raise AssertionError(("late controller", t, due))
            continue
        if t != due:
            continue
        pulse = None
        if pc.label == "test":
            pulse = (cells[0] == "1") ^ (cells[66] == "1" or cells[2] == "0")
        visits.append((t, pc, pulse))
        stride = STRIDE*code.credit**(levels(height)-growth)*(1 << k)
        if pc.label in ("reject", "stop"):
            due = None
        elif pc.label == "inc":
            rate = code.credit if pc.fast else 1
            if pc.paid+1 < rate:
                pc = pc._replace(paid=pc.paid+1)
                due = t+1
            else:
                q, residue = divmod(pc.phase, code.modulus)
                phase = q*code.modulus + (residue+1) % code.modulus
                pc = sc.PC("test", pc.side, pc.fast, phase, False)
                due = t+stride-rate
        elif pulse:
            if pc.half:
                pc, due = sc.PC("inc", pc.side, pc.fast, pc.phase), t+1
            else:
                pc, due = pc._replace(half=True), t+stride
        elif pc.fresh and not pc.half:
            pc, due = sc.PC("reject"), t+1
        else:
            pending, due = t+58, None
    return visits


def replay(code, m, n, *, word=0, ticks=None, backend="auto"):
    """Check every debit, credit, transfer and halt against source steps."""
    height = code.reserve(m)
    if ticks is None:
        ticks = STRIDE*(sc.stretch(code.power, height)*height+1)*levels(height)
    if ticks < 0:
        raise ValueError("negative observation time")
    row = sc._prefix_from_streams(ruler(code, m), operand(code, m, n), word, ticks)
    state = sc.State(start(code), n, 0)
    visits, lines = [], table(code)
    for t, pc, pulse in observe(code, m, row, ticks, backend):
        if pc != state.pc:
            raise AssertionError(("control", t, state, pc))
        if pulse is not None and pulse != ((state.y if pc.side else state.x) > 0):
            raise AssertionError(("operand", t, state, pulse))
        visits.append((t, state))
        state = advance(code, state, lines)
    return visits


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("--capacity", type=int)
    parser.add_argument("--ticks", type=int)
    args = parser.parse_args()
    for tick, state in replay(SEVEN, args.n if args.capacity is None else args.capacity,
                              args.n, ticks=args.ticks):
        print(tick, state)
