"""Reload a countdown from its own generated gate and read the replacement."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twin_race import _Compiler
from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair import field
from research.general.grid_revisit import grid_revisit_visit_quad_meet as meet
from research.general.grid_revisit import grid_revisit_visit_quad_toggle as toggle
from research.general.grid_revisit.grid_revisit_visit import Q
from research.general.grid_revisit.grid_revisit_visit_quad_meet_nand import COMMON, SHIELD
from research.general.grid_revisit.grid_revisit_visit_quad_pulse import TRACES
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


GAIN = "0100100000"
INVERT = "010000"
TERMINATOR = "110110100110110100000"


@dataclass(frozen=True)
class Op:
    k: int
    b: int
    lo: int
    hi: int

    def __post_init__(self):
        if min(self.k, self.lo, self.hi) < 0 or self.b not in (0, 1):
            raise ValueError("expected nonnegative sizes and one toggle bit")

    @property
    def size(self):
        return 667+1216*(self.lo+self.hi)

    @property
    def ticks(self):
        return 440+96*self.k+768*(self.lo+self.hi)

    def append(self, builder):
        def region(bits, pulses):
            if bits:
                builder.append(int(bits[::-1], 2), len(bits), Q[::-1]*pulses)

        builder.append(0, 0, Q[::-1]*(8*self.k))
        builder.append(int(toggle.install(self.b).data, 2) % (1 << 31), 31, "")
        builder.append(SHIELD, 126, COMMON[::-1])
        region("0001"+field("0100"), 3)
        region(field(GAIN*(8*self.hi)), 64*self.hi)
        region(field(INVERT), 5)
        region(field(GAIN*(8*self.lo)), 64*self.lo)
        region(field(TERMINATOR), 20)


@lru_cache(maxsize=16)
def _code(program):
    builder = _Compiler()
    for op in program:
        op.append(builder)
    if builder.width != sum(op.size for op in program) or builder.depth != sum(op.ticks for op in program):
        raise RuntimeError("incorrect program dimensions")
    return f"{builder.word:0{builder.width}b}" if builder.width else ""


def minimum(program):
    return max(0, (sum(op.size for op in program)-14+127)//128)


def install(h, j, program, backend="auto"):
    """The program region is compiled independently of both initial counts."""
    code = _code(tuple(program))
    if j < minimum(program):
        raise ValueError("increase the rising count to leave room for the program")
    row = meet.install(h, j, backend)
    w = meet.width(h)
    return Row(row.data[:-w-len(code)] + code + row.data[-w:], row.start, row.left, row.right)


class Trace(NamedTuple):
    engine: str
    counts: tuple
    gates: str
    markers: str
    outer: tuple


def _count(history):
    i = 0
    while history.startswith(Q, 12*i):
        i += 1
    if i % 8 or not history.startswith(meet.FENCE, 12*i):
        raise RuntimeError("incomplete countdown or missing 26-trit terminator")
    return i//8


def replay(h, j, program, *, flip_at=None, backend="auto"):
    """Observe a finite prefix and a continuing independent count on one orbit.

    flip_at changes a single generated site after its gate is observed.
    A command may wait only as long as the current train supplies pulses.
    """
    program = tuple(program)
    if flip_at is not None and flip_at not in range(len(program)):
        raise ValueError("expected a valid instruction index")
    x = install(h, j, program, backend)
    t, w, limit = 0, meet.width(h), h
    windows, lengths = [], []
    edit = None
    for i, op in enumerate((*program, None)):
        lengths.append(96*limit+len(meet.FENCE))
        windows.extend((u, u-w+1, 2) for u in range(t, t+lengths[-1]))
        if op is None:
            break
        a = t+96*op.k
        gate = (a+40, a+40-w-30)
        windows.append((*gate, 1))
        if flip_at == i:
            edit = gate
        windows.extend((u, u-w-222, 2) for u in range(a+140, a+152))
        t += op.ticks
        w += op.size
        limit = max(op.lo, op.hi)
    turns = sorted({0, 1, (t+lengths[-1])//96+1})
    for i in turns:
        r = meet.width(h)+36+152*(j+i)
        windows.extend((u, u-r+1, 2) for u in range(96*i, 96*i+12*(j+i)+11))

    order = sorted(range(len(windows)), key=lambda i: windows[i][0])
    engine, values = sample(x, [windows[i] for i in order], backend, flip=edit)
    raw = [""]*len(values)
    for i, value in zip(order, values):
        raw[i] = value
    it = iter(raw)
    counts, gates, markers, outer = [], [], [], []
    for i, n in enumerate(lengths):
        counts.append(_count(meet._trits(next(it) for _ in range(n))))
        if i == len(program):
            break
        if counts[-1] < program[i].k:
            raise ValueError(f"instruction {i} waits longer than the available count")
        gates.append(next(it))
        _, marker = toggle._read([next(it) for _ in range(12)])
        markers.append(str(marker))
    for i in turns:
        history = meet._trits(next(it) for _ in range(12*(j+i)+11))
        if history != Q*(j+i)+TRACES[0]:
            raise RuntimeError(f"independent pulse count changed at turn {i}")
        outer.append((i, j+i))
    return Trace(engine, tuple(counts), "".join(gates), "".join(markers), tuple(outer))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("h", type=int, help="initial countdown")
    parser.add_argument("ops", nargs="+", help="k,b,lo,hi for each instruction")
    parser.add_argument("--j", type=int, help="initial independent rising count")
    parser.add_argument("--flip-at", type=int, help="zero-based gate index")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    ops = [Op(*map(int, record.split(","))) for record in args.ops]
    j = args.j if args.j is not None else minimum(ops)
    trace = replay(args.h, j, ops, flip_at=args.flip_at, backend=args.backend)
    print("runner", trace.engine)
    print("counts", trace.counts)
    print("gate sites", trace.gates)
    print("markers", trace.markers)
    print("rising counts by turn", trace.outer)


if __name__ == "__main__":
    main()
