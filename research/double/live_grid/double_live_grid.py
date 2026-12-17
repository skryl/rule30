"""Fixed-window return rule for finite prefixes of arbitrary two-counter programs."""

import argparse
from typing import NamedTuple

from research.double.live.double_live import seed
from research.double.live_scale.double_live_scale import _prefix_from_streams
from research.general.orbits.orbits import sample
from research.two.halve.two_halve import WORD


class Instruction(NamedTuple):
    kind: str
    positive: int = 0
    zero: int = 0


class State(NamedTuple):
    pc: int
    x: int
    y: int

    def step(self, program):
        q, x, y = self
        op, yes, no = program[q]
        if op == "incX":
            return State(yes, x+1, y)
        if op == "incY":
            return State(yes, x, y+1)
        if op == "decX":
            return State(yes, x-1, y) if x else State(no, x, y)
        if op == "decY":
            return State(yes, x, y-1) if y else State(no, x, y)
        return self


def span(count):
    if count < 1:
        raise ValueError("empty program")
    return 4+7*count.bit_length()


def geometry(count, horizon):
    if horizon < 0:
        raise ValueError("negative horizon")
    side = 2*horizon+1
    layer = count*side*side
    return side, layer, (horizon+1)*layer


def _word(v, bits):
    return f"{v:0{bits}b}"[::-1]


def table(program, horizon):
    """Only program bits. Repeat all possible outgoing edges."""
    count = len(program)
    _, _, records = geometry(count, horizon)
    bits = count.bit_length()
    block = []
    for q, (op, yes, no) in enumerate(program):
        if not (0 <= yes < count and 0 <= no < count):
            raise ValueError("destination outside table")
        targets = [0]*6
        if op in ("incX", "incY"):
            targets[int(op == "incY")] = yes+1
        elif op in ("decX", "decY"):
            i = 2 if op == "decX" else 4
            targets[i:i+2] = [yes+1, no+1]
        elif op != "halt":
            raise ValueError("unknown instruction")
        block.append(("1110" if op == "halt" else "1100")+_word(q, bits))
        block.extend(_word(v, bits) for v in targets)
    return "".join(block)*(records//count)


def rails(count, horizon, x, y):
    """Raw independent unary comparisons. No program or simulation state."""
    if x < 0 or y < 0:
        raise ValueError("negative register")
    side, _, _ = geometry(count, horizon)
    bits = count.bit_length()
    block = []
    for i in range(side):
        for j in range(side):
            u, v = x+i > horizon, y+j > horizon
            row = str(int(u))+str(int(v))+"10"+"1"*bits
            row += "".join(str(int(level))*bits for level in
                           (True, True, u, not u, v, not v))
            block.append(row*count)
    return "".join(block)*(horizon+1)


def install(program, horizon, x, y, word=0):
    return seed(table(program, horizon), rails(len(program), horizon, x, y), word)


class Packet(NamedTuple):
    pc: int
    x_positive: bool
    y_positive: bool
    halt: bool
    words: tuple

    def edge(self):
        edges = [(i, v-1) for i, v in enumerate(self.words) if v]
        if len(edges) != int(not self.halt):
            raise AssertionError(("ambiguous physical choice", self))
        return edges[0] if edges else None

    def lag(self, count, horizon):
        """Only six geometric lengths and the current packet are needed."""
        side, layer, _ = geometry(count, horizon)
        edge = self.edge()
        if edge is None:
            return 64*span(count)*layer
        k, target = edge
        moves = (side*count, count, -side*count, 0, -count, 0)
        return 64*span(count)*(layer+target-self.pc+moves[k])


def windows(count, launch):
    yield launch, -123, 65
    yield launch+187, -64, len(WORD)
    for i in range(4, span(count)):
        yield launch+64*i+61, 1, 1


def packet(count, data):
    """Fixed simultaneous status probes and forward AND outputs."""
    flags, alarm, *pulses = data
    bits = count.bit_length()
    fields = [int("".join(pulses[i:i+bits])[::-1], 2)
              for i in range(0, 7*bits, bits)]
    return Packet(fields[0], flags[-1] == "1", flags[0] == "0", alarm == WORD,
                  tuple(fields[1:]))


def first_tick(count, horizon, q):
    side, _, _ = geometry(count, horizon)
    if not 0 <= q < count:
        raise ValueError("invalid initial label")
    return 64*span(count)*(count*(side*horizon+horizon)+q)


def observe(count, horizon, q, row, backend="auto", *, flip=None):
    """Sample one unedited orbit, unless the optional edit is requested.

    Gather all possible windows for efficiency. Each return uses only
    the currently selected packet, without consulting any other window.
    """
    _, _, records = geometry(count, horizon)
    gap = 64*span(count)
    queries = (w for j in range(records) for w in windows(count, j*gap))
    _, raw = sample(row, queries, backend, flip=flip)
    stride = span(count)-2
    t = first_tick(count, horizon, q)
    visits = []
    for _ in range(horizon+1):
        start = (t//gap)*stride
        event = packet(count, raw[start:start+stride])
        visits.append((t, event))
        t += event.lag(count, horizon)
    return visits


def replay(program, horizon, initial, *, word=0, backend="auto"):
    """Check each return against a separate ordinary instruction step."""
    count = len(program)
    a = table(program, horizon)
    b = rails(count, horizon, initial.x, initial.y)
    row = _prefix_from_streams(a, b, word, 64*len(a))
    state = initial
    visits = observe(count, horizon, state.pc, row, backend)
    for t, event in visits:
        ready = program[state.pc].kind == "halt"
        if event[:4] != (state.pc, state.x > 0, state.y > 0, ready):
            raise AssertionError(("state", t, state, event))
        after = state.step(program)
        if not ready and event.edge()[1] != after.pc:
            raise AssertionError(("edge", t, state, event))
        state = after
    return visits


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("--steps", type=int, default=1)
    args = parser.parse_args()
    example = (Instruction("decX", 0, 1), Instruction("halt"))
    for tick, event in replay(example, args.steps, State(0, args.x, 0)):
        print(tick, event)
