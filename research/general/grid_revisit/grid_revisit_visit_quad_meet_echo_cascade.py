"""Two consecutive gates choose a write or add to a retained Q count."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_beat_return import _Compiler, pack
from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_trio_branch import _steady
from research.general.grid_revisit import grid_revisit_visit_quad_meet as meet
from research.general.grid_revisit import grid_revisit_visit_quad_meet_echo as echo
from research.general.grid_revisit import grid_revisit_visit_quad_toggle as toggle
from research.general.grid_revisit.grid_revisit_visit import Q
from research.general.grid_revisit.grid_revisit_visit_quad_meet_echo_fork import Op, field
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


PLATES = ("100011100111010000", "100001011101000110")


class Command(NamedTuple):
    op: Op
    d: int

    def bits(self):
        if self.d not in (0, 1):
            raise ValueError("expected a binary plate index")
        raw = self.op.bits()
        return raw[:34]+field(PLATES[self.d]+"110000")+raw[262:]

    @property
    def ticks(self):
        return self.op.ticks+108

    @property
    def rays(self):
        return self.op.rays+168


class Record(NamedTuple):
    u: int
    v: int
    d: int
    first: int
    second: int
    count: int
    marker: int
    result: int


def install(h, program, backend="auto"):
    src = echo.install(h, backend)
    if not program:
        raise ValueError("expected at least one command")
    builder = _Compiler()
    for command in program:
        pack(builder, command.bits(), command.ticks//12)
    if builder.width != sum(command.rays for command in program):
        raise RuntimeError("assignment width mismatch")
    target = _steady(builder.depth)
    limit = builder.width+632*(builder.depth//12)
    while builder.planes != target and builder.width < limit:
        pack(builder, echo.STOCK)
    if builder.planes != target:
        raise RuntimeError("failed to restore periodic stock")
    raw = f"{builder.word:0{builder.width}b}"
    return Row(raw+src.data, src.start-len(raw), src.left, src.right)


def replay(h, program, *, flip=None, backend="auto"):
    """flip=(j, 1 or 2) toggles the indicated generated bit after sampling it.

    The natural run and each diagnostic start from exactly the same row.
    """
    if not program:
        raise ValueError("expected at least one command")
    row = install(h, program, backend)
    t, r, bound = 0, 36, 2*h
    windows, sizes = [], []
    intervention = None
    for j, cmd in enumerate(program):
        for k in (6, 8, 106):
            windows.append((t, t-r-k, 1))
        for stage, age, offset in ((1, 6, 16), (2, 220, 332)):
            gate = t+age, t+age-r-offset
            windows.append((*gate, 1))
            if flip == (j, stage):
                intervention = gate
        length = 48*bound+12
        windows.extend((u, u-r-429, 2) for u in range(t+276, t+276+length))
        bound += cmd.op.write+cmd.op.add
        t += cmd.ticks
        r += cmd.rays
        final = 48*bound+26
        windows.extend((u, u-r+1, 2) for u in range(t, t+final))
        sizes.append((length, final))
    if flip is not None and intervention is None:
        raise ValueError("expected a command index and gate 1 or 2")
    order = sorted(range(len(windows)), key=lambda j: windows[j][0])
    engine, observed = sample(row, [windows[j] for j in order], backend, flip=intervention)
    data = [""]*len(order)
    for j, word in zip(order, observed):
        data[j] = word
    it = iter(data)
    traces = []
    for length, final in sizes:
        bits = tuple(int(next(it)) for _ in range(5))
        pulses, marker = toggle._read([next(it) for _ in range(length)])
        history = meet._trits(next(it) for _ in range(final))
        count = 0
        while history.startswith(Q*4, 48*count):
            count += 1
        if pulses % 4 or not history.startswith(meet.FENCE, 48*count):
            raise RuntimeError("incomplete pulse count or missing F")
        traces.append(Record(*bits, pulses//4, marker, count))
    return engine, traces


def parse(word):
    try:
        bits, w, a = word.split(",")
        u, v, d = map(int, bits)
        return Command(Op(u, v, int(w), int(a)), d)
    except ValueError as error:
        raise ValueError("expected UVD,W,A") from error


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("h", type=int, help="initial value is 2*h")
    parser.add_argument("commands", nargs="+", type=parse, metavar="UVD,W,A")
    parser.add_argument("--flip", type=int, nargs=2, metavar=("COMMAND", "GATE"))
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    edit = tuple(args.flip) if args.flip else None
    name, traces = replay(args.h, args.commands, flip=edit, backend=args.backend)
    print("runner", name)
    print("slot   u v d  first second  kept marker  result")
    for j, r in enumerate(traces):
        print(f"{j:4d}   {r.u} {r.v} {r.d}  {r.first:5d} {r.second:6d}"
              f"  {r.count:4d} {r.marker:6d}  {r.result:6d}")


if __name__ == "__main__":
    main()
