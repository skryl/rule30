"""A physical priority branch from two adjacent Rule 30 rays.

The ordinary one-label DECY input supplies the launch. A dedicated
first-pass consumer decrements Y, decrements X, or emits halt. The
trigger for the first action steers both later gates on the orbit.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.two_ray.overview.two_ray import State
from research.two_six.log.two_six_log import DEFAULT_RAYS, _room
from research.two_six.valve_alu.two_six_valve_alu import after
from research.two_six.valve_loader.two_six_valve_loader import compile_row
from research.two_six.valve_native.two_six_valve_native import PROGRAM, boot


class Flags(NamedTuple):
    dec_y: int
    halt: int
    dec_x: int

    @property
    def mode(self):
        if sum(self) != 1:
            raise ValueError("expected exactly one active signal")
        if self.dec_y:
            return "third"
        return "half" if self.dec_x else "stay"


def observe(row, force=None):
    """If requested, intervene at just one site after 27 ticks."""
    z = after(row, 27)
    if force is not None:
        if force not in (0, 1):
            raise ValueError("expected one control bit")
        z = z._replace(value=z.value ^ ((z.read(22) ^ force) << 22))
    return Flags(z.read(22), after(z, 24).read(23), after(z, 70).read(23))


def header(reader, u, flags):
    """Write 6, physical alarm, 6 and read the operands."""
    port = u.port
    _room(port.width+12, reader.limit)
    reader.dest = reader.dest[0], port.width+3
    port, _ = reader.write(port, 6, lag=97)
    port, _ = reader.write(port, flags.halt)
    return reader.write(port, 6, lambda tr: (u.operands(tr, 0), tr.raw(u.port.width+3)))


def sweep(reader, unit):
    """Replay a complete control pass and its arithmetic writes."""
    flags = observe(unit.port.row)
    i = unit.offset+3*(unit.first+unit.digits+3)
    _room(i+3*(unit.digits+2), reader.limit)
    port, (values, alarm) = header(reader, unit, flags)
    prev = 0
    for k in range(unit.digits):
        b, c = values
        dest = reader.dest[0]+3, reader.dest[1]
        port, values = reader.digit(port, flags.mode, prev, b, c,
                                   lambda tr: unit.operands(tr, k+1), dest)
        prev = b

    def result(tr):
        return tuple(tr.letter(i+3*j) for j in range(unit.digits+1)), tr.raw(unit.port.width+3)

    dest = i, reader.dest[1]
    port, (digits, bit) = reader.digit(port, flags.mode, prev, *values, result, dest)
    if alarm != bit or bit != flags.halt:
        raise AssertionError("alarm changed during the sweep")
    return port, digits, bit


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--x", type=int, default=0)
    parser.add_argument("--y", type=int, default=0)
    parser.add_argument("--max-rays", type=int, default=DEFAULT_RAYS)
    parser.add_argument("--header", action="store_true")
    parser.add_argument("--finish", action="store_true")
    args = parser.parse_args()
    row = compile_row(PROGRAM, State(0, args.x, args.y))
    reader, unit = boot(row, args.max_rays)
    z = unit.port.row
    flags = observe(z)
    print("loaded", unit.port.now, flags, flags.mode)
    print("forced low", observe(z, 0), "forced high", observe(z, 1))
    if args.finish:
        port, digits, bit = sweep(reader, unit)
        print("accepted", port.now, "digits", digits, "alarm", bit)
    elif args.header:
        port, (_, alarm) = header(reader, unit, flags)
        print("accepted", port.now, "alarm", alarm)


if __name__ == "__main__":
    main()
