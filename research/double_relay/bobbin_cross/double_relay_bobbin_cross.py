"""Two-register cyclic tag control in eight phases.

The replay uses a binary FIFO. Each command consumes one actual head and
uses only the current phase to select a possible append. Arithmetic is a
separate oracle for checking the two boundaries, packed writes and probes.
"""
from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass
from typing import NamedTuple

from research.general.rule30.rule30 import Program

X, Y, A, B = "10000000", "0100", "0010", "00010000"


@dataclass(frozen=True)
class Control:
    x: int
    y: int

    def __post_init__(self):
        if min(self.x, self.y) < 0:
            raise ValueError("negative multiplier")

    @property
    def program(self):
        return Program((A, B*2, X*3, Y, A*self.x, B*3, X*2, Y*self.y))


FREE = Control(3, 3)
CANCEL = Control(0, 0)


@dataclass(frozen=True)
class State:
    p: int
    x: int
    y: int

    def __post_init__(self):
        if self.p not in (0, 1) or min(self.x, self.y) < 0:
            raise ValueError("invalid phase or negative register")

    @property
    def first(self):
        return X*self.x + Y*self.y

    @property
    def second(self):
        return A*self.x + B*self.y

    def mid(self, c):
        q = self.p ^ (self.y & 1)
        return State(q, (c.x if self.p else 1)*self.x, (5*self.y+self.p)//2)

    def finish(self, c):
        r = self.p ^ (self.x & 1)
        return State(r, (5*self.x+1-self.p)//2, (c.y if r else 1)*self.y)

    def turn(self, c=FREE):
        return self.mid(c).finish(c)

    @property
    def choices(self):
        q = self.p ^ (self.y & 1)
        return q, q ^ (self.x & 1)


def prescribe(pairs):
    """Solve a finite control prefix by independently lifting the two seeds."""
    x = y = 1
    for k, (q, r) in enumerate(pairs):
        if q not in (0, 1) or r not in (0, 1):
            raise ValueError("expected binary pairs")
        state = State(0, x, y)
        for _ in range(k):
            state = state.turn()
        old_q, old_r = state.choices
        dy = q ^ old_q
        dx = r ^ old_r ^ dy
        x += dx << k
        y += dy << k
    return x, y


class Round(NamedTuple):
    start: int
    state: State
    mid: State
    after: State
    end: int
    probes: tuple[int, int] | None


def _check(got, want, label):
    if got != want:
        raise AssertionError((label, got, want))


def replay(x, y, rounds, c=FREE):
    """Run continuous literal commands, comparing against the register model."""
    if rounds < 0:
        raise ValueError("negative round count")
    state = State(0, x, y)
    tape = deque(state.first)
    rules = c.program.rules
    tick = 0
    for _ in range(rounds):
        if not tape:
            break
        start = tick
        mid = state.mid(c)
        after = mid.finish(c)
        probes = None
        if c == FREE and state.x and state.y:
            # Use only the already reached register counts to check the samples.
            z, rem = divmod(state.y, 3 if state.p else 1)
            _check(rem, 0, "normalized right count")
            probes = start + 8*state.x+4*z+1, start + len(tape)+4*state.x+2
        first_size = len(tape)
        for sweep in (0, 1):
            for i in range(len(tape)):
                if not tape:
                    raise AssertionError(("early exhaustion", tick))
                bit = tape.popleft()
                out = rules[tick % 8] if bit == "1" else ""
                tape.extend(out)
                if sweep == 0 and i < 8*state.x and i % 8 == 0:
                    _check((bit, out), ("1", A*(c.x if state.p else 1)), tick)
                if sweep == 1 and i >= 4*mid.x and (i-4*mid.x) % 8 == 3:
                    _check((bit, out), ("1", Y*(c.y if after.p else 1)), tick)
                if probes and tick in probes:
                    _check((int(bit), bool(out)), (state.p, bool(state.p)), tick)
                tick += 1
            want = (mid.p, mid.second) if sweep == 0 else (after.p, after.first)
            _check((tick % 8, "".join(tape)), (4*want[0], want[1]), tick)
        _check(tick, start+first_size+4*mid.x+8*mid.y, "round duration")
        if probes and not start < probes[0] < probes[1] < tick:
            raise AssertionError("probe order")
        yield Round(start, state, mid, after, tick, probes)
        state = after


def diagnostic(n, m, bit):
    """Change only the first X high. Return the two actual generated tapes."""
    if n < 1 or m < 0 or bit not in (0, 1):
        raise ValueError("expected n positive, m nonnegative and one bit")
    word = str(bit)+State(0, n, m).first[1:]
    phase = 0
    after = []
    for _ in range(2):
        for phase, word in CANCEL.program.states(word, len(word), phase):
            pass
        after.append((phase, word))
    model = State(0, n-1+bit, m).mid(CANCEL)
    final = model.finish(CANCEL)
    _check(after, [(4*model.p, model.second), (4*final.p, final.first)], "edit")
    return after


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("x", type=int, nargs="?", default=2)
    p.add_argument("y", type=int, nargs="?", default=1)
    p.add_argument("--cancel", action="store_true")
    p.add_argument("--rounds", type=int, default=4)
    p.add_argument("--registers", action="store_true",
                   help="print the arithmetic projection only, without expanding tapes")
    args = p.parse_args()
    table = CANCEL if args.cancel else FREE
    if args.registers:
        state = State(0, args.x, args.y)
        print("k p x y")
        for k in range(args.rounds+1):
            print(k, state.p, state.x, state.y)
            if not (state.x or state.y):
                break
            state = state.turn(table)
    else:
        print("start p x y q r next_x next_y end probes")
        for e in replay(args.x, args.y, args.rounds, table):
            print(e.start, e.state.p, e.state.x, e.state.y, e.mid.p,
                  e.after.p, e.after.x, e.after.y, e.end, e.probes or "-")


if __name__ == "__main__":
    main()
