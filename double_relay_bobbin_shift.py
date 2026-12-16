"""Replay the eight-phase feedback table using literal cyclic-tag commands."""

from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass, replace

X, Y = "1000", "00100000"


def token(bit):
    return f"0{int(bit)}010000"


def release(bit):
    return token(bit) + Y*bit


TABLE = X*3, X, Y*2, release(0), "", X, Y*2, release(1)


@dataclass(frozen=True)
class State:
    x: int
    y: int
    pc: int = 0
    pad: int = 0

    def turn(self):
        q = self.x % 2
        return State((3*self.x+1)//2+self.pc, 2*self.y+q, q, q)

    def tape(self):
        return X*(self.x+self.pad)+token(self.pc)+Y*self.y

    def marker(self):
        return 4*(self.x+self.pad)


@dataclass(frozen=True)
class Pass:
    start: int
    state: State
    generated: int
    reused: int
    bank: int


class Tape:
    def __init__(self, state):
        self.data = deque(state.tape())
        self.t = 0
        self.phase = 4*state.pad

    def read(self):
        raw = self.data.popleft()
        word = TABLE[self.phase] if raw == "1" else ""
        self.data.extend(word)
        self.phase = (self.phase+1) % 8
        self.t += 1
        return int(raw), word

    def advance(self, target):
        if target < self.t:
            raise AssertionError("out-of-order command")
        while self.t < target:
            self.read()

    def check(self, state):
        if self.phase != 4*state.pad or "".join(self.data) != state.tape():
            raise AssertionError(("boundary", self.t, self.phase, state))


def replay(x, y, steps):
    """Check the full queue and both reuses of every generated choice."""
    if min(x, y, steps) < 0:
        raise ValueError("expected nonnegative arguments")
    s = State(x, y)
    d = Tape(s)
    rows = []
    for _ in range(steps):
        d.check(s)
        q = s.x % 2
        t = d.t
        g = t+s.marker()+3
        nxt = s.turn()
        u = t+len(d.data)
        r = u+nxt.marker()+1
        b = r+9+16*s.y
        d.advance(g)
        if d.read() != (1, release(q)):
            raise AssertionError(("marker write", g))
        d.advance(u)
        d.check(nxt)
        # Look ahead on a copy. Advance the original exactly one pass.
        probe = Tape(nxt)
        probe.data, probe.phase, probe.t = d.data.copy(), d.phase, d.t
        probe.advance(r)
        if probe.read() != (q, X*q):
            raise AssertionError(("marker decision", r))
        probe.advance(b)
        if probe.read() != (q, Y*(2*q)):
            raise AssertionError(("extra bank decision", b))
        rows.append(Pass(t, s, g, r, b))
        s = nxt
    return rows


def edited(x, y, k, extra=0):
    """One source-bit intervention after k+1 complete passes."""
    if min(x, y, k, extra) < 0:
        raise ValueError("expected nonnegative arguments")
    a = State(x, y)
    d = Tape(a)
    for _ in range(k+1):
        d.advance(d.t+len(d.data))
        a = a.turn()
        d.check(a)
    d.advance(d.t+a.marker()+1)
    if int(d.data[0]) != a.pc:
        raise AssertionError("wrong head before edit")
    d.data[0] = str(1-a.pc)
    b = replace(a, pc=1-a.pc)
    d.advance(d.t+7+8*a.y)
    a, b = a.turn(), b.turn()
    d.check(b)
    if abs(a.x-b.x) != 1 or a.y != b.y:
        raise AssertionError("first register was not toggled")
    for j in range(extra+1):
        d.advance(d.t+len(d.data))
        a, b = a.turn(), b.turn()
        d.check(b)
        if ((a.y ^ b.y) >> j) & 1 != 1:
            raise AssertionError("lost changed bit")
    return a, b


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("x", type=int)
    cli.add_argument("y", type=int)
    cli.add_argument("--steps", type=int, default=6)
    args = cli.parse_args()
    print("pass  x  y  pc  bit  write  replay-X  replay-YY")
    for j, row in enumerate(replay(args.x, args.y, args.steps)):
        s = row.state
        print(j, s.x, s.y, s.pc, s.x % 2, row.generated, row.reused, row.bank)
    print("Ordinary and edited after the first generated bit", edited(args.x, args.y, 0))
