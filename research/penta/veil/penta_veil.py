"""A single time-based moving reader on a finite Rule 30 patch.

Boot mode receives only a sampler of ordinary cells and a fixed program.
It starts at time zero. The separate checker uses a binary CTS interpreter.
The example tables are small, since actual periods grow exponentially.
"""

import argparse
from dataclasses import dataclass

from research.compass.tally.compass_tally import Board, calibration, evolve
from research.general.rule30.rule30 import Program, Row, binary

Q = Board(0, "0")
MATCH = Program(("00", "01"))


def rep(m):
    return (8**m - 1) // 7


def fit(word, boot=True):
    """Set the initial phase one tap at a time, using only the input."""
    m = len(binary(word))
    if not m:
        raise ValueError("the startup protocol expects a nonempty word")
    base = 4 * rep(m) + 1
    s = 0

    def bit(i, t):
        return calibration(Q.header, Q.distance(i), Q.P * (s + t) + 1)

    for i, d in enumerate(word):
        if boot and bit(3*i, 16*rep(i)) != (i+1 == m):
            s += 8**i
        period = 4 * 8**i
        if bit(3*i+1, period - base % period) != int(d):
            s += 2 * 8**i
    return s


def compile_row(word, boot=True):
    """Exact finite endpoints, common to every input of this length."""
    s = fit(word, boot)
    depth = 2 * (Q.P * 3 * rep(len(word)) + 1)
    value = evolve(int(Q.header[::-1], 2) << depth, Q.P * s + 1)
    data = f"{value:0{depth+len(Q.header)}b}"[::-1]
    return Row(data, -depth)


@dataclass(frozen=True)
class Cell:
    tick: int
    site: int
    bit: int

    @property
    def ray(self):
        return self.site - self.tick


class Rays:
    """Advance a clipped exact right-moving suffix of the installed row."""

    def __init__(self, row):
        if row.right != "0":
            raise ValueError("need a blank right tail")
        self.row = row
        self.depth = self.tick = self.data = 0

    def __call__(self, time, rank):
        tick = Q.P * time
        depth = Q.distance(rank)
        if depth > self.depth or tick < self.tick:
            self.depth = max(64, depth, self.depth)
            top = self.row.start + len(self.row.data)
            self.data = sum(self.row[j] << (j+self.depth) for j in range(-self.depth, top))
            self.tick = 0
        self.data = evolve(self.data, tick-self.tick)
        self.tick = tick
        return Cell(tick, tick-depth, (self.data >> (self.depth-depth)) & 1)


@dataclass(frozen=True)
class Move:
    opening: int
    head: Cell
    keys: tuple[Cell, ...]
    written: str
    next_time: int


def dimensions(t):
    digits = oct(t)[2:][::-1]
    k = len(digits) - len(digits.lstrip("1357"))
    m = len(digits) - len(digits.lstrip("23"))
    return k, len(digits), m


def step(program, sample, t):
    """The sole evolving argument is the date in panel periods."""
    if t % 8 == 0:
        index = len(oct(t+2)) - 3
        probe = sample(t, 3*index)
        return Move(t, probe, (), "", t+2 if probe.bit else 8*t+16)
    k, e, m = dimensions(t)
    if k == e:
        return None
    head = sample(t + 8**k, 3*k+1)
    v = program.rules[k % len(program.rules)] if head.bit else ""
    pop = 3 if t // 8**k % 8 == 4 else 1
    later = t + pop * 8**k
    keys = ()
    if v:
        due = 4 * 8**(e+len(v)-1) - 4 * rep(m) - 1
        keys = tuple(sample(due, 3*(e+j)+1) for j in range(len(v)))
        for j, bit in enumerate(v):
            later += (6 if int(bit) == keys[j].bit else 4) * 8**(e+j)
        if not head.tick < Q.P * due < Q.P * later:
            raise AssertionError("misordered mask visit")
    if head.tick > Q.P * later:
        raise AssertionError("head after next opening")
    return Move(t, head, keys, v, later)


def observe(program, sample, t=0):
    while (move := step(program, sample, t)) is not None:
        yield move
        t = move.next_time


def replay(word, program=MATCH, steps=4, boot=True):
    """Compare actual physical samples with an independent tag interpreter."""
    sample = Rays(compile_row(word, boot))
    stream = observe(program, sample, 0 if boot else 2*rep(len(word)))
    checks = []
    if boot:
        for i in range(len(word)):
            move = next(stream)
            if move.head.bit != (i+1 == len(word)):
                raise AssertionError(("length marker", move))
            checks.append(move)
    assigned = {}
    for k, (phase, queue) in enumerate(program.states(word, steps)):
        if not queue:
            if next(stream, None) is not None:
                raise AssertionError("walk continued past empty")
            break
        if k == steps:
            break
        move = next(stream)
        checks.append(move)
        if dimensions(move.opening) != (k, k+len(queue), len(word)):
            raise AssertionError(("date", move))
        if move.head.bit != int(queue[0]):
            raise AssertionError(("head", queue, move))
        if k in assigned:
            earlier = assigned[k]
            if earlier.ray != move.head.ray or earlier.tick >= move.head.tick:
                raise AssertionError(("reread", move))
        v = program.rules[phase] if queue[0] == "1" else ""
        if v != move.written or len(v) != len(move.keys):
            raise AssertionError(("append", move))
        for j, key in enumerate(move.keys):
            assigned[k+len(queue)+j] = key
    return checks


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--rules", default="00,01")
    ap.add_argument("--words", default="10,01")
    ap.add_argument("--steps", type=int, default=4)
    ap.add_argument("--direct", action="store_true", help="supply the opening for a known length")
    args = ap.parse_args()
    p = Program(tuple(args.rules.split(",")))
    for w in args.words.split(","):
        print(w, "phase", fit(w, not args.direct))
        for z in replay(w, p, args.steps, not args.direct):
            tag = "size" if z.opening % 8 == 0 else "head"
            print(f" {z.opening:6} {tag} t={z.head.tick} x={z.head.site} {z.head.bit}",
                  f"write={z.written or '-'} masks={''.join(str(a.bit) for a in z.keys) or '-'}",
                  "next", z.next_time)


if __name__ == "__main__":
    main()
