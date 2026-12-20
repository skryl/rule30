"""Send the generated C' cell into the next physical operation.

At a public visit j the receiver is ready, whether its input is still
active or reaching the final visit. Its output is another Rule 30 marker.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay_rail_twin_race import _Compiler
from research.bobbin.relay.bobbin_relay_rail_twenty_three_field import (
    HEAD, RESTORE, field, record,
)
from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_beat import GAIN, gate
from research.bobbin.relay.bobbin_relay_rail_twenty_three_ripple import HISTORY
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


LEAD = "0002020012120"
CYCLE = ("2002122000202012220212122201220121212122021212220212212121220202"
         "1212220212121212122" + LEAD)
PRIOR = "12212122012201220122012120012122012"


def pack(builder, bits, k=0):
    builder.append(int(bits[::-1], 2), len(bits), HISTORY*k)


def release(builder, j, b, c, twin):
    builder.append(0x2DA8, 20, CYCLE[::-1]*j + LEAD[::-1])
    placed = 6*(1-b)+8*c
    builder.append(0x79D74D283580+placed, 48, PRIOR[::-1])
    pack(builder, field("1010000"), 6)
    if twin:
        pack(builder, field("00000000"), 6)


def initial(builder):
    return Row(f"{builder.word:0{builder.width}b}", 1-builder.width)


def direct(i, j, bc, *, twin=False):
    if not 0 <= j <= i or len(binary(bc)) != 2:
        raise ValueError("expected a visit 0..i and two binary pins")
    builder = _Compiler()
    pack(builder, f"{HEAD[0]:016b}"[::-1] + field(RESTORE)*i)
    b, c = map(int, bc)
    release(builder, j, b, c, twin)
    return initial(builder)


def observe(row, n, j, *, twin=False, flip=False, backend="auto"):
    t, x = gate(j, n)
    arrival = (t+3, x)
    exit_tick = 96*j+(192 if twin else 120)
    exit_ray = n+(290 if twin else 178)
    windows = [(t, x, 1), (*arrival, 1), (exit_tick+6, exit_tick+7-exit_ray, 1)]
    return sample(row, windows, backend, flip=arrival if flip else None)


@dataclass(frozen=True)
class Action:
    m: int
    uvbc: str

    def __post_init__(self):
        if self.m < 1 or len(binary(self.uvbc)) != 4:
            raise ValueError("expected a positive duration parameter and bits UVBC")

    @property
    def date(self):
        return 10+8*self.m

    @property
    def clock(self):
        return 1152+768*self.m

    @property
    def rays(self):
        return 1722+1216*self.m

    def emit(self, builder):
        u, v, b, c = map(int, self.uvbc)
        pack(builder, record(u, v) + field(GAIN)*(8*self.m)
             + record(0, 0) + field("0"*8))
        release(builder, self.date, b, c, True)


def setup(actions, h):
    """Complete a finite calculation from one seed bit on blank exteriors."""
    if h not in (0, 1):
        raise ValueError("expected a single seed bit")
    builder = _Compiler()
    builder.append(HEAD[h], 16, "")
    for op in actions:
        op.emit(builder)
    return initial(builder)


@dataclass(frozen=True)
class Event:
    tick: int
    site: int
    incoming: str
    carry: str
    active: str
    result: str
    outgoing: str


def trace(row, delays, *, flip=None, backend="auto"):
    """The sampling geometry requires only the delays, independent of UVBC and H."""
    t, n = 0, 16
    windows = [(6, -9, 1)]
    marks = []
    for m in delays:
        stage = Action(m, "0000")
        delta, x = gate(stage.date, n+stage.rays-290)
        marks.append((t+delta+3, t+x))
        windows.extend([(t+450, t+450-n-659, 1), (t+delta, t+x, 1),
                        (t+delta+3, t+x, 1)])
        t += stage.clock
        n += stage.rays
        windows.append((t+6, t+7-n, 1))
    if flip is not None and flip not in range(len(marks)):
        raise ValueError("flip index outside the program")
    engine, data = sample(row, windows, backend,
                          flip=None if flip is None else marks[flip])
    return engine, tuple(Event(*mark, *data[4*j:4*j+5]) for j, mark in enumerate(marks))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", nargs="*", default=["2/0110", "1/0111", "3/1010"])
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--flip", type=int, help="diagnostic inversion of a C' cell by stage")
    args = parser.parse_args()
    actions = [Action(int(m), bits) for m, bits in (s.split("/") for s in args.program)]
    row = setup(actions, args.seed)
    engine, events = trace(row, [a.m for a in actions], flip=args.flip)
    print(f"{engine}   patch {len(row.data)}   blank exteriors")
    if args.flip is not None:
        print(f"Diagnostic run. Flip C' just after stage {args.flip} is sampled.")
    print(" j   tick    site   UVBC   H  carry   A  C'  next H")
    for j, (a, e) in enumerate(zip(actions, events, strict=True)):
        print(f"{j:2} {e.tick:6} {e.site:7}   {a.uvbc}   {e.incoming}  {e.carry:>5}   "
              f"{e.active}   {e.result}  {e.outgoing:>6}")


if __name__ == "__main__":
    main()
