"""A generated Reel Z record drives Forward, returns to X and repeats forever."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.forward.overview.forward_gate import PACKETS, command, program
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool import spindle_burst, spindle_duet

HEAD = int(
    "71c41ba5eb9b5bc4dbc3b8959f531bcfeb634bff296e8f641045de9961374f7d1"
    "b0c708bc54aa8476b95c834dc13720d3720d3704dc13720d3704dc13704dc834dc13704d", 16)
ENTRANCE = f"{HEAD:0549b}"[::-1]
OUTLET = (16, 8, 0x366A)
CLOCK = 0xEE0FBB


class Sweep(NamedTuple):
    x: str
    y: str
    z: str
    pin: int
    registers: tuple
    emission: str


def ticks(n):
    return 692+312*n


def stride(n):
    return 1021+456*n


def _inverse(targets, a, b, duration):
    """Produce the inverse westward from the two packed temporal columns."""
    mask = (1 << duration)-1
    for target in targets:
        column = (a | b) | (int(target) << duration)
        step = 1
        while step <= duration:
            column ^= column >> step
            step *= 2
        yield str(column & 1)
        a, b = column & mask, a


def layers(n, tail=()):
    """Outlet and any finite postprogram under the fixed effective 12-tick edge."""
    duration = ticks(n)-8
    clock = [CLOCK >> (2*i) & 3 for i in range(12)]
    a, b = (sum(((clock[i % 12] >> offset) & 1) << i for i in range(duration))
            for offset in (0, 1))
    goal = spindle_burst.compile_parts((OUTLET, *tail))
    return "".join(_inverse(goal[::-1], a, b, duration))[::-1]


def panel(ops):
    return PACKETS[2]+"".join(PACKETS[op] for op in reversed(ops))+ENTRANCE


def finite(initial, ops, tail):
    """Install a single sweep with an arbitrary following strip."""
    n = len(ops)
    stock = layers(n, tail)+panel(ops)
    return Row(stock+spindle_duet.byte(initial), 549-len(stock))


@lru_cache(maxsize=24)
def periodic_prefix(controller, cycles):
    """Enough sites of the one infinite tail to cover the complete sampled cone.

    The east end is padded with blank cells only in this *stock generator*.
    The physical run starts separately, with the actual east operand.
    """
    n = len(controller)
    block = layers(n)+panel(controller)
    x = int(block[::-1], 2)
    a = b = 0
    for t in range(ticks(n)):
        a |= (x & 1) << t
        b |= ((x >> 1) & 1) << t
        x ^= (x >> 1) | (x >> 2)
    out = list(block[::-1])
    # Each requested target is an earlier item of this same growing stock.
    targets = (out[i] for i in range((cycles-1)*stride(n)))
    for bit in _inverse(targets, a, b, ticks(n)):
        out.append(bit)
    return "".join(reversed(out))


def layout(initial, ops, controller, cycles):
    if initial not in (0, 1) or cycles < 1 or len(ops) != len(controller):
        raise ValueError("use a bit, a positive cycle count and equal command lengths")
    if any(op not in range(4) for op in (*ops, *controller)):
        raise ValueError("each command is one column of a Boolean gate")
    source = periodic_prefix(tuple(controller), cycles)
    first = panel(ops)
    return Row(source[:-len(first)]+first+spindle_duet.byte(initial), 549-len(source))


def marker(n, cycle):
    tick = ticks(n)*cycle+41
    return tick, tick-stride(n)*cycle+489


def windows(n, cycles):
    for i in range(cycles):
        date, start = ticks(n)*i, -stride(n)*i
        for age, site, width in ((0, 549, 8), (7, 535, 12), (17, 522, 8),
                                 (31, 496, 12), (41, 483, 8)):
            yield date+age, start+site+date+age, width
        for k in range(n+1):
            tick = date+60+312*(k+1)
            yield tick, start-456*k+tick, 4
        tick = date+ticks(n)
        yield tick, start+549-stride(n)+tick, 8


def decode(row):
    x, y0, z0, y1, z1, *raw, emission = row
    y = "".join(q[4:12][::-1] for q in (y0, y1) if q[8] != q[9])+y0[:4][::-1]
    z = "".join(q[::-1] for q in (z0, z1) if q[6] != q[7])
    return Sweep(x[::-1], y, z, int(z1[6]), tuple(raw), emission[::-1])


def replay(initial, ops, controller, cycles, backend="auto", *, edit=None):
    """Evaluate a fixed prefix of one orbit, optionally toggling one generated Z pin."""
    n = len(ops)
    row = layout(initial, ops, controller, cycles)
    if edit is not None and not 0 <= edit < cycles:
        raise ValueError("edit a cycle within the observed range")
    change = None if edit is None else marker(n, edit)
    engine, raw = sample(row, windows(n, cycles), backend, flip=change)
    return engine, [decode(raw[i:i+n+7]) for i in range(0, len(raw), n+7)]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", help="one independent operand bit per first-sweep gate")
    parser.add_argument("--gates", help="one hex truth table per bit, default NAND")
    parser.add_argument("--initial", type=int, choices=(0, 1), default=0)
    parser.add_argument("--cycles", type=int, default=5)
    parser.add_argument("--edit", type=int, help="cycle of a single generated Z pin flip")
    args = parser.parse_args()
    ops = tuple(command(*pair) for pair in program(args.data, args.gates))
    # Later sweeps apply a single flip followed by holds.
    controller = tuple(1 if i == 0 else 2 for i in range(len(ops)))
    engine, runs = replay(args.initial, ops, controller, args.cycles, edit=args.edit)
    print(engine, "ticks per sweep", ticks(len(ops)), "stride", stride(len(ops)))
    for index, sweep in enumerate(runs):
        print(index, "X", sweep.x, "Y", sweep.y, "Z", sweep.z, "pin", sweep.pin,
              "registers", "".join(z[0] for z in sweep.registers), "X'", sweep.emission)
