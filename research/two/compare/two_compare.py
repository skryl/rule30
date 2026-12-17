"""Instruction-level replay of Rule30.Two.Compare on a single Rule 30 cone."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.double.compare.double_compare import pulse
from research.double.counter.double_counter import BASE, MARKER, install
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Config:
    pc: str
    x: int
    y: int

    def __post_init__(self):
        if self.pc not in ("x", "y", "check", "growX", "growY", "stop"):
            raise ValueError("unknown instruction")
        if min(self.x, self.y) < 0 or (self.pc == "check" and self.x) or (
                self.pc == "stop" and (self.x or self.y)):
            raise ValueError("illegal machine configuration")

    def step(self):
        """Ordinary two-counter semantics, independent of all physical timings."""
        x, y = self.x, self.y
        if self.pc == "x":
            return Config("y", x-1, y) if x else Config("check", 0, y)
        if self.pc == "y":
            return Config("x", x, y-1) if y else Config("growY", x, 0)
        if self.pc == "check":
            return Config("growX", 0, y-1) if y else Config("stop", 0, 0)
        if self.pc == "growX":
            return Config("growX", x+1, y)
        if self.pc == "growY":
            return Config("growY", x, y+1)
        return self

    def dates(self):
        """Signed pulse indices and offset in the canonical encoding."""
        x, y = self.x, self.y
        return {"x": (x, y, -7), "y": (x+1, y, -6), "check": (0, y, -6),
                "growX": (-x, y+1-x, 0), "growY": (x+1-y, -y, 0),
                "stop": (0, 0, 0)}[self.pc]


def follow(pc, zero):
    """The observer receives a PC and the current value of site zero only."""
    if pc == "x":
        return ("check" if zero else "y"), 1
    if pc == "y":
        return ("growY", 6) if zero else ("x", 2047)
    if pc == "check":
        return ("stop" if zero else "growX"), 6
    if pc in ("growX", "growY"):
        return pc, 2048
    if pc == "stop":
        return pc, 0
    raise ValueError("unknown instruction")


def evolve(row, n, backend="auto"):
    """Advance a finite patch and one complete period of each background."""
    left, right = len(row.left), len(row.right)
    start = row.start-n
    _, (bits,) = sample(row, [(n, start-left, left+len(row.data)+2*n+right)], backend)
    return Row(bits[left:-right], start, bits[:left][::-1], bits[-right:])


def encode(s, mask=BASE, backend="auto"):
    i, j, z = s.dates()
    state = pulse(i, j, mask)
    if z == 0:
        return install(state, backend)
    return evolve(install(state.at(-1), backend), 64+z, backend)


def replay(x, y, ticks, mask=BASE, backend="auto"):
    """Check every tick for halting and follow the PC without a source clock."""
    if ticks < 0:
        raise ValueError("negative time")
    state = Config("x", x, y)
    row = encode(state, mask, backend)
    _, trace = sample(row, [(t, 0, 11) for t in range(ticks+1)], backend)
    visits = []
    due = 0
    stopped = None
    for t, word in enumerate(trace):
        if t == due:
            zero = word[0] == "1"
            pc, cost = follow(state.pc, zero)
            visits.append((t, state, zero))
            if state.pc == "stop":
                stopped = t
            else:
                successor = state.step()
                if pc != successor.pc:
                    raise AssertionError(("control", state, zero, t))
                state = successor
                due = t+cost
        if (word == MARKER+"00") != (stopped == t):
            raise AssertionError(("alarm", t, word, stopped))
    return visits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--mask", type=lambda s: int(s, 0), default=BASE)
    parser.add_argument("--ticks", type=int, default=8200)
    args = parser.parse_args()
    print("   tick   pc        X       Y   site 0")
    for t, u, v in replay(args.x, args.y, args.ticks, args.mask):
        print(f"{t:7}   {u.pc:6} {u.x:4} {u.y:7}   {int(v)}")
