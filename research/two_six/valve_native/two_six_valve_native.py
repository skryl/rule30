"""A raw two-counter branch on the ordinary one-label DECY seed.

The first branch reads one newly computed Rule 30 cell. Forcing that
cell affects the dependent gate exactly when X is empty. No calculator
or decoded number is supplied to the gate.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.two_ray.overview.two_ray import State
from research.two_six.log.two_six_log import DEFAULT_RAYS, _room
from research.two_six.valve.two_six_valve import Reply
from research.two_six.valve_alu.two_six_valve_alu import after
from research.two_six.valve_learn.two_six_valve_learn import Port, Reader
from research.two_six.valve_loader.two_six_valve_loader import compile_row, receive
from research.two_six.valve_pipe.two_six_valve_pipe import Unit

PROGRAM = (("decY", 0, 0),)


class Trace(NamedTuple):
    x_empty: int
    y_empty: int
    active: int
    early: int
    joint: int

    @property
    def command(self):
        return 0, "third" if self.active else "stay"


def observe(row):
    """Offsets from a physical acceptance, on the moving right edge."""
    return Trace(row.read(16), after(row, 2).read(22), after(row, 3).read(22),
                 after(row, 4).read(24), after(row, 9).read(23))


def amend(row, b):
    """Replace only the depth-22 bit of the third row by b."""
    if b not in (0, 1):
        raise ValueError("need a single bit")
    r = after(row, 3)
    return Reply(r.value ^ ((r.read(22) ^ b) << 22), r.length)


def probe(row, b):
    return after(amend(row, b), 6).read(23)


def boot(row, max_rays=DEFAULT_RAYS):
    """Load the unchanged DECY program and use the raw third tick."""
    data = receive(row)
    if data.table != PROGRAM:
        raise ValueError("expected the one-label DECY loop")
    _room(len(data.key), max_rays)
    reader = Reader(row, max_rays)
    u = Port(after(row, len(data.key)), (), 0, len(data.key))
    for bit in data.key[:-3]:
        u = reader.move(u, (bit,), 1, 0, 0)
    reader.dest = 7, 4
    u = reader.move(u, data.key[-3:], 0, *reader.dest)
    active = after(u.row, 3).read(22)
    command = 0, "third" if active else "stay"
    return reader, Unit(u, data.table, 0, 1, data.digits, command, None)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--x", type=int, default=0)
    parser.add_argument("--y", type=int, default=1)
    parser.add_argument("--max-rays", type=int, default=DEFAULT_RAYS)
    args = parser.parse_args()
    row = compile_row(PROGRAM, State(0, args.x, args.y))
    reader, unit = boot(row, args.max_rays)
    r = unit.port.row
    t = unit.port.now
    print("loaded", t, "taps", len(reader.sites), "command", unit.command)
    print("choice", (t+3, t-5), "follow-up", (t+9, t))
    print(observe(r))
    print("forced low", probe(r, 0), "forced high", probe(r, 1))


if __name__ == "__main__":
    main()
