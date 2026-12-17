"""A two-counter machine that repeatedly halves a unary input in Rule 30."""
import argparse
from typing import NamedTuple

from research.double.live.double_live import detector, seed
from research.general.orbits.orbits import sample

WORD = detector(False)
STRIDE = 128


def levels(capacity):
    if capacity < 0:
        raise ValueError("negative capacity")
    return max(1, capacity.bit_length())


def ruler(capacity):
    """One reference bead per pass, independent of the input value."""
    return "".join("10" if j == 1 << k else "00"
                   for k in range(levels(capacity)) for j in range(capacity+1))


def data(capacity, n):
    """All passes use the same unmodified pair of inclusive and strict unary words."""
    if not 0 <= n <= capacity:
        raise ValueError("value outside capacity")
    return ("11"*n + "10" + "00"*(capacity-n))*levels(capacity)


def install(capacity, n, word=0):
    return seed(ruler(capacity), data(capacity, n), word)


class State(NamedTuple):
    pc: str
    x: int
    y: int

    def step(self):
        """One ordinary instruction, independent of capacity or physical time."""
        pc, x, y = self
        if pc == "stop":
            return self
        if pc == "reject":
            return State(pc, x+1, y)
        side, phase = pc.split(".")
        other = "y" if side == "x" else "x"
        active, passive = (x, y) if side == "x" else (y, x)
        if phase == "earn":
            passive += 1
            following = side+".even"
        elif active:
            active -= 1
            following = side+"."+{"first": "one", "one": "earn",
                                  "even": "odd", "odd": "earn"}[phase]
        else:
            following = {"first": "reject", "one": "stop", "even": other+".first",
                         "odd": "reject"}[phase]
        if side == "x":
            return State(following, active, passive)
        return State(following, passive, active)


def observe(capacity, row, ticks, backend="auto"):
    """Track the PC from two cells, the current scale, and the sweep clock.

    The input and the two numerical register values are unavailable to this
    observer. Consecutive visits to the reject loop are compressed. The halt
    word is still checked at every physical tick, even after either exit.
    """
    if ticks < 0:
        raise ValueError("negative time")
    levels(capacity)
    _, raw = sample(row, ((t, -123, 126) for t in range(ticks+1)), backend)
    visits = []
    due, k, side, phase = 0, 0, "x", "first"
    period = STRIDE*(capacity+1)
    for t, cells in enumerate(raw):
        if t == due:
            live = None if phase in ("earn", "stop", "reject") else cells[0] != cells[66]
            pc = phase if phase in ("stop", "reject") else side+"."+phase
            visits.append((t, pc, live))
            if phase in ("stop", "reject"):
                due = None
            elif phase == "earn":
                phase, due = "even", t+(STRIDE << k)-1
            elif live and phase in ("one", "odd"):
                phase, due = "earn", t+1
            elif live:
                phase, due = ("one" if phase == "first" else "odd"), t+(STRIDE << k)
            elif phase == "even":
                k += 1
                side = "y" if side == "x" else "x"
                phase, due = "first", k*period
            elif phase == "one":
                phase, due = "stop", t+59
            else:
                phase, due = "reject", t+1
        if (cells[-67:] == WORD) != (visits[-1][:2] == (t, "stop")):
            raise AssertionError(("unexpected alarm status", t))
    return visits


def replay(capacity, n, *, ticks=None, word=0, backend="auto"):
    """Verify the physical observer against the source instruction trace."""
    if ticks is None:
        ticks = STRIDE*(capacity+1)*levels(capacity)+128
    row = install(capacity, n, word)
    visits = []
    s = State("x.first", n, 0)
    for t, pc, live in observe(capacity, row, ticks, backend):
        if s.pc != pc:
            raise AssertionError(("instruction", t, s, pc))
        if live is not None and live != ((s.x if pc.startswith("x.") else s.y) > 0):
            raise AssertionError(("debit", t, s, live))
        visits.append((t, s))
        s = s.step()
    return visits


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("--capacity", type=int)
    parser.add_argument("--ticks", type=int)
    args = parser.parse_args()
    m = args.n if args.capacity is None else args.capacity
    for t, s in replay(m, args.n, ticks=args.ticks):
        print(t, s)
