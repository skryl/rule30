"""Read either two-counter predicate with one physical Rule 30 sample.

Every output digit comes from three header samples in the same
six-symbol alphabet. Synchronization and transfers remain external.
"""

from argparse import ArgumentParser

from research.two_ray.overview.two_ray import State
from research.two_six.overview.two_six import initial
from research.two_six.log.two_six_log import DEFAULT_RAYS, _room, encode
from research.two_six.valve.two_six_valve import seek
from research.two_six.valve_alu.two_six_valve_alu import after
from research.two_six.valve_learn.two_six_valve_learn import Port, Reader as BaseReader
from research.two_six.valve_loader.two_six_valve_loader import patch, receive
from research.two_six.valve_pipe.two_six_valve_pipe import Unit as BaseUnit
from research.two_six.valve_track.two_six_valve_track import header, trace


SYMBOL = (4, 3, 0, 5, 2, 1)


def compile_row(table, state, cells=96):
    pc, digits = initial(table, state)
    return patch(encode(table, (pc, tuple(SYMBOL[d] for d in digits))), cells)


def command(tr, table, pc, i):
    """Read exactly the requested branch wire. Low means X=0, high means Y>0."""
    op, *args = table[pc]
    if op == "decX":
        return (args[1], "stay") if tr.raw(i) else (args[0], "half")
    if op == "decY":
        return (args[0], "third") if tr.raw(i+2) else (args[1], "stay")
    if op == "incX":
        return args[0], "twice"
    if op == "incY":
        return args[0], "triple"
    if op == "halt":
        return pc, "stay"
    raise ValueError("invalid operation")


def sample(row, source, offsets):
    """Align a literal by waiting, then visit the readout in time order."""
    image = sum(row.read(j) << (16-j) for j in range(17))
    wait = seek(image, source, 0)
    values = []
    time = 0
    for delay in offsets:
        row = after(row, wait+delay-time)
        time = wait+delay
        values.append(row.output)
    return row, time, values


def capture(row, mode, a, b, c):
    """Input and output wires are in the dual alphabet."""
    if any(d not in range(6) for d in (a, b, c)):
        raise ValueError("invalid symbol")
    if mode == "stay":
        _, lag, (hi, mi, lo) = sample(row, b, (9, 52, 316))
    elif mode in ("twice", "third"):
        d, e = (a, b) if mode == "twice" else (b, c)
        row, t, (lo,) = sample(row, d, (105,))
        _, u, (mi, hi) = sample(row, (e & 6) | lo, (162, 248))
        lag = t+u
    elif mode in ("triple", "half"):
        d, e = (b, a) if mode == "triple" else (c, b)
        row, t, (mi, hi) = sample(row, e, (162, 248))
        _, u, (lo,) = sample(row, (d & 1) | (mi << 1), (105,))
        lag = t+u
    else:
        raise ValueError("invalid arithmetic mode")
    return lag, lo | (mi << 1) | (hi << 2)


class Unit(BaseUnit):
    def operands(self, tr, k):
        i = self.offset+3*(self.first+k)
        return (tr.letter(i) if k < self.digits else SYMBOL[0],
                tr.letter(i+3) if k+1 < self.digits else SYMBOL[0])


class Reader(BaseReader):
    def digit(self, port, mode, a, b, c, probe, dest):
        lag, value = capture(port.row, mode, a, b, c)
        return self.write(port, value, probe, lag, dest)


def boot(row, max_rays=DEFAULT_RAYS):
    """Use only stationary incoming bits and the moving scanner."""
    data = receive(row)
    _room(len(data.key), max_rays)
    track = Reader(row, max_rays)
    u = Port(after(row, len(data.key)), (), 0, len(data.key))
    for bit in data.key[:-3]:
        u = track.move(u, (bit,), 1, 0, 0)
    first = data.pc+1
    offset = len(data.table)*(2+2*len(data.table))
    track.dest = offset+3*first, offset
    u = track.move(u, data.key[-3:], 0, *track.dest)
    choice = command(trace(u), data.table, data.pc, track.dest[0])
    return track, Unit(u, data.table, data.pc, first, data.digits, choice, None)


def dispatch(track, u):
    """Write one complete fresh control block and coded digit word."""
    pc, mode = u.command
    new_first = u.first+u.digits+len(u.table)+2
    i = u.offset+3*new_first
    _room(i+3*(u.digits+2), track.limit)
    port, (values, _) = header(track, u)
    prev = SYMBOL[0]
    for k in range(u.digits):
        b, c = values
        dest = track.dest[0]+3, track.dest[1]
        port, values = track.digit(port, mode, prev, b, c, lambda tr: u.operands(tr, k+1), dest)
        prev = b

    def result(tr):
        return command(tr, u.table, pc, i), tr.raw(u.port.width+3)

    dest = i, u.port.width+3
    port, (cmd, alarm) = track.digit(port, mode, prev, *values, result, dest)
    return Unit(port, u.table, pc, new_first, u.digits+1, cmd, alarm)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--operation", default="incX",
                        choices=("incX", "incY", "decX", "decY", "halt"))
    parser.add_argument("--x", type=int, default=0)
    parser.add_argument("--y", type=int, default=0)
    parser.add_argument("--finish", action="store_true")
    parser.add_argument("--header", action="store_true")
    parser.add_argument("--cells", type=int, default=96)
    parser.add_argument("--max-rays", type=int, default=DEFAULT_RAYS)
    args = parser.parse_args()
    op = args.operation
    p = ((op, 0),) if op.startswith("inc") else (
        ((op, 0, 0),) if op.startswith("dec") else ((op,),))
    track, u = boot(compile_row(p, State(0, args.x, args.y), args.cells), args.max_rays)
    print("boot", u.port.now, "command", u.command, "input", u.operands(trace(u.port), 0)[0])
    if args.finish:
        v = dispatch(track, u)
        tr = trace(v.port)
        i = v.offset+3*v.first
        print("next", v.port.now, "command", v.command, "alarm", v.alarm,
              "X zero", tr.raw(i), "Y positive", tr.raw(i+2),
              "symbols", tuple(tr.letter(i+3*j) for j in range(v.digits)))
    elif args.header:
        port, (_, alarm) = header(track, u)
        print("header", port.now, "alarm", alarm)


if __name__ == "__main__":
    main()
