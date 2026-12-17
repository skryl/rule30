"""Compile finite phase tables into Rule 30. See Rule30.Two.ProgramInput."""
import argparse
from typing import NamedTuple

from research.double.live.double_live import seed
from research.general.orbits.orbits import sample

DETECTOR = "".join("1" if j == 125 or 0 < j <= 124 and j % 2 == 0 else "0"
                   for j in range(129))
PERIOD = 576


def _bits(xs):
    return "".join("1" if b else "0" for b in xs)


def _put(n):
    if n < 0:
        raise ValueError("expected a natural number")
    return "1"*n + "0"


class Line(NamedTuple):
    go: int
    lt: bool
    eq: bool
    gt: bool


def _check(table, q):
    if not 0 <= q < len(table) or any(not 0 <= r.go < len(table) for r in table):
        raise ValueError("invalid phase table or entry point")


def encode(table, q, x, y, word=0):
    """Binary input to the one fixed Lean encoder, including a sign bit for word."""
    _check(table, q)
    if word < 0:
        raise ValueError("negative payload")
    rs = "".join(_put(r.go) + _bits(r[1:]) for r in table)
    return _put(len(table)-1) + _put(q) + rs + _put(x) + _put(y) + "0" + f"{word:b}"[::-1]


def controls(table, q, x):
    """Emit the control bits paired with the X beads, independently of Y."""
    _check(table, q)
    if x < 0:
        raise ValueError("negative X")
    entries = []
    for _ in range(x+1):
        r = table[q]
        entries.append(r[1:])
        q = r.go
    return entries


def train_x(masks, x):
    if x < 0 or len(masks) <= x:
        raise ValueError("expected one record per X bead, including the sentinel")
    return "".join(_bits((1, n < x, lt, 1, n < x, eq, n < x, 0, gt))
                   for n, (lt, eq, gt) in enumerate(masks[:x+1]))


def train_y(y):
    if y < 0:
        raise ValueError("negative Y")
    return "101111111"*y + "001101101"


def install(table, q, x, y, word=0):
    """Both streams are generated separately and padded to the Lean patch length."""
    b = train_x(controls(table, q, x), x)
    c = train_y(y)
    size = 9*(x+y+1)
    return seed(b.ljust(size, "0"), c.ljust(size, "0"), word)


class State(NamedTuple):
    pc: str
    q: int | None
    x: int
    y: int

    def step(self, table):
        """One Minsky instruction. This is independent of the physical observer."""
        pc, q, x, y = self
        if pc == "x":
            return State("y", q, x-1, y) if x else State("check", q, 0, y)
        if pc == "y":
            r = table[q]
            if y:
                return State("x", r.go, x, y-1)
            return State("stop" if r.gt else "growY", None, x, 0)
        if pc == "check":
            r = table[q]
            stop = r.lt if y else r.eq
            return State("stop" if stop else "growX", None, 0, max(0, y-1))
        if pc in ("growX", "growY"):
            return State(pc, None, x+(pc == "growX"), y+(pc == "growY"))
        if pc != "stop":
            raise ValueError("invalid instruction")
        return self


def observe(row, ticks, backend="auto"):
    """Read instruction kinds from the orbit alone, without phase or table.

    Start in X. Each test reads one current zero bit. A comparison
    exit then reads the program selector at site -126 on arrival.
    Check the entire halt word on every tick up to and including ticks.
    """
    if ticks < 0:
        raise ValueError("negative time")
    _, raw = sample(row, ((t, -126, 129) for t in range(ticks+1)), backend)
    pc, due = "x", 0
    visits = []
    for t, cells in enumerate(raw):
        if t == due:
            if pc in ("lt", "eq", "gt"):
                if cells[1:] != DETECTOR[1:]:
                    raise AssertionError(("exit", t, pc))
                pc = "stop" if cells[0] == "0" else ("growY" if pc == "gt" else "growX")
            visits.append((t, pc))
            if pc == "x":
                pc = "check" if cells[5] == "1" else "y"
                due += 57
            elif pc == "y":
                pc, delta = ("gt", 386) if cells[124] == "1" else ("x", 519)
                due += delta
            elif pc == "check":
                pc, delta = ("eq", 194) if cells[124] == "1" else ("lt", 2)
                due += delta
            elif pc == "stop":
                due = None
            else:
                due += PERIOD
        if (cells == DETECTOR) != (visits[-1] == (t, "stop")):
            raise AssertionError(("halt", t))
    return visits


def replay(table, q, x, y, ticks, word=0, backend="auto"):
    row = install(table, q, x, y, word)
    visits = []
    s = State("x", q, x, y)
    for t, pc in observe(row, ticks, backend):
        if pc != s.pc:
            raise AssertionError(("branch", t, pc, s))
        visits.append((t, s))
        s = s.step(table)
    return visits


EXAMPLE = (Line(1, False, True, False), Line(2, True, False, False), Line(1, False, False, True))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--phase", type=int, default=0)
    parser.add_argument("--ticks", type=int, default=2500)
    args = parser.parse_args()
    for t, s in replay(EXAMPLE, args.phase, args.x, args.y, args.ticks):
        print(t, s)
