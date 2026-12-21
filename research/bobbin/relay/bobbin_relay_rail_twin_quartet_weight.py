"""Count high prefix parities on a stream of separate positive inputs.

The two control sites in a record carry the same bit. The remaining
1,750 rays execute seven ordinary gates, including a count update.
The parity, count and unread supply remain on the same Rule 30 orbit.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay import bobbin_relay_rail_twin_quartet as quartet
from research.bobbin.relay import bobbin_relay_rail_twin_quartet_binary as binary
from research.general.lamp_stop.quint_digit import traces
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

SUFFIX = "STTTCTS"
SPAN = 4376
TICKS = 3270


@lru_cache(maxsize=2)
def record(bit):
    suffix, tick = quartet._pack(SUFFIX, 6)
    word = suffix+binary.literal(bit)
    assert tick == 6+1305 and len(word) == SPAN
    return word


@dataclass(frozen=True)
class Weight:
    row: Row
    tick: int
    ray: int
    bound: int

    def port(self, j):
        if j < 0:
            raise ValueError("expected a nonnegative instruction index")
        return self.tick+TICKS*j, self.ray+SPAN*j

    def pins(self, j):
        return tuple(-self.port(j)[1]-i for i in binary.PINS)


def _append(prefix, port, bound, program, period):
    if not period:
        raise ValueError("expected a nonempty period")
    data = "".join(record(b) for b in reversed(program))+prefix.data
    stock = "".join(record(b)[::-1] for b in period)
    assert len(prefix.data) == port[1]
    return Weight(Row(data, 1-len(data), stock, "0"), *port, bound)


def direct(data, program, period="0"):
    """Start at count zero with a single initial parity pin at site -2."""
    return _append(binary.initial("11", data, 0), binary.port(2), 0, program, period)


def connected(data, flag, code, mask, program, period="0"):
    """Start with the parity and count supplied by an eight-state processor."""
    from research.track.spool.spindle_portal_shade_latch_rotor_feed import connect
    source = connect(data, flag, code, mask, 0, "11")
    return _append(source.row, source.port(2), source.blocks, program, period)


def observe(machine, count, *, backend="auto"):
    if count < 0:
        raise ValueError("expected a nonnegative instruction count")
    ports = [machine.port(k) for k in range(count+1)]
    engine, raw = traces(machine.row, ports, 28+15*(machine.bound+count), backend=backend)
    return engine, [quartet.decode(t) for t in raw]


def readings(machine, count, *, backend="auto"):
    """Read just the scheduled first-low and parity sites on one orbit."""
    if count < 0:
        raise ValueError("expected a nonnegative instruction count")
    groups = []
    for k in range(count+1):
        t, n = machine.port(k)
        group = []
        for r in range(machine.bound+k+1):
            tick = t+15*r+10
            group.append(((tick, tick-n+2, 1), (tick+8, tick+8-n+1, 1)))
        groups.append(group)
    windows = sorted({q for group in groups for pair in group for q in pair})
    engine, raw = sample(machine.row, windows, backend)
    values = dict(zip(windows, raw, strict=True))
    result = []
    for group in groups:
        i = next((r for r, (c, _) in enumerate(group) if values[c] == "0"), None)
        result.append(None if i is None else (i, int(values[group[i][1]])))
    return engine, result


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("program")
    cli.add_argument("--parity", type=int, choices=(0, 1), default=0)
    cli.add_argument("--rotor", nargs=4, metavar=("DATA", "FLAG", "CODE", "MASK"))
    cli.add_argument("--period", default="1")
    cli.add_argument("--rounds", type=int, default=3)
    cli.add_argument("--backend", default="auto")
    cli.add_argument("--cells", action="store_true", help="sample only the single-cell probes")
    args = cli.parse_args()
    if args.rounds < 0:
        cli.error("expected a nonnegative number of rounds")
    if args.rotor:
        z, b, g, a = args.rotor
        w = connected(z, int(b), g, int(a, 0), args.program, args.period)
    else:
        w = direct(args.parity, args.program, args.period)
    n = len(args.program)+len(args.period)*args.rounds
    reader = readings if args.cells else observe
    backend, samples = reader(w, n, backend=args.backend)
    print(backend, "first instruction sites", *w.pins(0))
    print("count and parity bit" if args.cells else "count and parity label", *samples)


if __name__ == "__main__":
    main()
