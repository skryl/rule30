"""Self-delimiting stationary startup for the online two-counter reader.

Only compile_row receives a program and counters. The controller
gets a Rule 30 row and reads one stationary bit per physical tick.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.two_ray.overview.two_ray import State, validate
from research.two_ray.overview.two_ray_stored import decode
from research.two_six.overview.two_six import initial
from research.two_six.log.two_six_log import DEFAULT_RAYS, LimitError, Record, _room, encode
from research.two_six.valve.two_six_valve import Reply, evolve
from research.two_six.valve_alu.two_six_valve_alu import after
from research.two_six.valve_pipe.two_six_valve_pipe import Port, Unit, command, listen, snapshot
from research.two_six.valve_scout.two_six_valve_scout import Scout, dispatch, header


def pack(word):
    """Western end in the low bit, arithmetic head in the upper 17."""
    p = 1 << 16
    for n, b in enumerate(word):
        if b not in (0, 1):
            raise ValueError("the input stream must be binary")
        p <<= 1
        p |= (evolve(p, n) & 1) ^ b
    return p


def patch(word, cells=96):
    """The executable moving projection uses the reverse bit order."""
    width = 17+len(word)
    if cells < width:
        raise LimitError(f"the startup stream needs {width} moving positions")
    raw = format(pack(word), f"0{width}b")
    return Reply(int(raw[::-1], 2), cells)


def compile_row(table, state, cells=96):
    validate(table, state)
    return patch(encode(table, initial(table, state)), cells)


class Loaded(NamedTuple):
    key: tuple
    table: tuple
    pc: int
    digits: int


def receive(row):
    """At tick t the same physical site lies 17+t behind the right edge."""
    word = []

    def take():
        nonlocal row
        value = row.read(17+len(word))
        word.append(value)
        row = after(row, 1)
        return value

    size = 1
    while not take():
        size += 1
    for _ in range(size*(1+2*size)):
        take()
    table = decode(tuple(word))
    first = 0
    digits = []
    while True:
        d = sum(take() << j for j in range(3))
        if d == 7:
            break
        if d == 6:
            if digits:
                raise ValueError("more than one record")
            first += 1
        else:
            digits.append(d)
    if not 1 <= first <= size or not digits:
        raise ValueError("invalid input record")
    key = tuple(word)
    if key != encode(table, Record(first-1, tuple(digits))):
        raise ValueError("noncanonical program")
    return Loaded(key, table, first-1, len(digits))


def boot(row, max_rays=DEFAULT_RAYS):
    """The receiver and the tap search both start on this same row."""
    data = receive(row)
    _room(len(data.key), max_rays)
    tracker = Scout(row, max_rays)
    tracker.find(len(data.key))
    if tracker.now < len(data.key):
        raise AssertionError("late stationary input")
    width = len(data.key)-3
    delta, tr = listen(tracker.row, tracker.sites, (), data.key, width)
    t = tracker.now+delta
    first = data.pc+1
    offset = len(data.table)*(2+2*len(data.table))
    choice = command(tr, data.table, data.pc, offset+3*first)
    port = Port(snapshot(tr.cols, tr.local+width), tracker.sites, tr.prime(0, width), t+width)
    return tracker, Unit(port, data.table, data.pc, first, data.digits, choice, None)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--halt", action="store_true")
    parser.add_argument("--finish", action="store_true")
    parser.add_argument("--cells", type=int, default=96)
    parser.add_argument("--max-rays", type=int, default=DEFAULT_RAYS)
    args = parser.parse_args()
    p = (("halt",),) if args.halt else (("incX", 0),)
    row = compile_row(p, State(0, 0, 0), args.cells)
    track, u = boot(row, args.max_rays)
    print("input", u.port.width+3, "boot", u.port.accepted,
          "ready", u.port.now, "command", u.command)
    if args.finish:
        out = dispatch(track, u)
        port, alarm = out.port, out.alarm
        print("next command", out.command, "digits", out.digits)
    else:
        port, (_, alarm) = header(track, u)
    print("taps", len(track.sites), "probes", track.probes,
          "accepted", port.accepted, "ready", port.now, "alarm", alarm)


if __name__ == "__main__":
    main()
