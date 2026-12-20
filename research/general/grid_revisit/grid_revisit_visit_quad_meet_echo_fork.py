"""Two literal sites generate a conditional assignment on a live pulse count."""

from argparse import ArgumentParser
from dataclasses import dataclass
from typing import NamedTuple

from research.bobbin.relay.bobbin_relay_rail_twenty_three_pair_trio import field, record
from research.general.grid_revisit import grid_revisit_visit_quad_meet as meet
from research.general.grid_revisit import grid_revisit_visit_quad_meet_echo as echo
from research.general.grid_revisit import grid_revisit_visit_quad_toggle as toggle
from research.general.grid_revisit.grid_revisit_visit import Q
from research.general.grid_revisit.grid_revisit_visit_quad_meet_loop import GAIN, TERMINATOR
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Op:
    u: int
    v: int
    write: int
    add: int

    def __post_init__(self):
        if min(self.write, self.add) < 0 or self.u not in (0, 1) or self.v not in (0, 1):
            raise ValueError("expected two bits and two nonnegative amounts")

    @property
    def ticks(self):
        return 1464+1392*(self.write+self.add)

    @property
    def rays(self):
        return 2176+2080*(self.write+self.add)

    def bits(self):
        # The unbounded input count and the output of the gate are unknown here.
        head = 0xf8aa8 | (self.u << 6) | (self.v << 8)
        program = "1" + "0"*(8*self.write) + "011" + "0"*(8*self.add) + "01"
        return (f"{head:020b}"[::-1] + field("010000"+GAIN) +
                "".join(record(True, bit) for bit in program) + field(TERMINATOR))


def install(h, op, backend="auto"):
    row = echo.install(h, backend)
    code = op.bits()
    if len(code) != op.rays:
        raise RuntimeError("field width mismatch")
    return Row(code[::-1]+row.data, row.start-len(code), row.left, row.right)


class Reading(NamedTuple):
    engine: str
    u: int
    v: int
    gate: int
    remaining: int
    marker: int
    output: int
    later: str


def replay(h, op, *, backend="auto", force_high=False, probes=3):
    """Watch the initial gate, its intermediate pulse count and the final write.

    force_high is a diagnostic. The reported gate is sampled before intervention.
    The default run uses only the original row.
    """
    if probes < 0:
        raise ValueError("expected a nonnegative number of later probes")
    x = install(h, op, backend)
    gate = 6, -46
    edit = gate if force_high and not (x[-42] or not x[-44]) else None
    windows = [(0, -42, 1), (0, -44, 1), (*gate, 1)]
    first = 96*h+12
    count = 48*(2*h+op.add+op.write)+26
    windows.extend((t, t-297, 2) for t in range(168, 168+first))
    ray = 36+op.rays
    windows.extend((t, t-ray+1, 2) for t in range(op.ticks, op.ticks+count))
    for k in range(probes):
        t = op.ticks+220+408*k
        windows.append((t, t-ray-276-632*k, 1))
    order = sorted(range(len(windows)), key=lambda j: windows[j][0])
    engine, observed = sample(x, [windows[j] for j in order], backend, flip=edit)
    data = [""]*len(order)
    for j, bits in zip(order, observed):
        data[j] = bits
    pulses, marker = toggle._read(data[3:3+first])
    history = meet._trits(data[3+first:3+first+count])
    n = 0
    while history.startswith(Q*4, 48*n):
        n += 1
    if pulses % 4 or not history.startswith(meet.FENCE, 48*n):
        raise RuntimeError("incomplete pulse group or missing output terminator")
    return Reading(engine, *map(int, data[:3]), pulses//4, marker, n, "".join(data[3+first+count:]))


def aligned(op):
    """Endless Q input, with one fixed alarm aperture for every program."""
    return Row(op.bits()[::-1], 760, echo.STOCK, toggle.install().right)


def alarm(op, *, backend="auto", through=None, flip_gate=False):
    """Report every observed discrepancy between (0,1) and (12,13) twelve ticks later.

    The returned time refers to the first row of the pair. Finite observations
    are only a check of the corresponding all-time Lean criterion.
    """
    pulses = op.ticks//12+4*op.write
    start = 12*(pulses % 56)+1896*(pulses//56)
    if through is None:
        through = start+2887
    if through < 0:
        raise ValueError("expected a nonnegative sampling horizon")
    edit = (6, op.rays+749) if flip_gate else None
    windows = ((t, 0, 14) for t in range(through+13))
    engine, data = sample(aligned(op), windows, backend, flip=edit)
    times = [t for t in range(through+1) if data[t][:2] != data[t+12][12:14]]
    return engine, start, through, times


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("h", type=int, help="initial count is 2*h")
    parser.add_argument("u", type=int)
    parser.add_argument("v", type=int)
    parser.add_argument("write", type=int, help="replace the count with this amount on high")
    parser.add_argument("add", type=int, help="add this amount to the count on low")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--force-high", action="store_true")
    parser.add_argument("--alarm", action="store_true",
                        help="replace the finite count h with an endless clock")
    args = parser.parse_args()
    op = Op(args.u, args.v, args.write, args.add)
    if args.alarm:
        if args.force_high:
            parser.error("the alarm replay uses an unedited run")
        engine, start, through, times = alarm(op, backend=args.backend)
        print("runner", engine)
        print("armed silence through tick", start-1)
        print("observations through tick", through)
        print("first discrepancy", times[0] if times else "none observed")
        print("total discrepancies", len(times))
        return
    out = replay(args.h, op, backend=args.backend, force_high=args.force_high)
    print("runner", out.engine)
    print("inputs at −42, −44", out.u, out.v)
    print("gate at −46 on tick 6", out.gate)
    print("count and marker after 168 ticks", out.remaining, out.marker)
    print("updated count at tick", op.ticks, "=", out.output)
    print("later reports", out.later)


if __name__ == "__main__":
    main()
