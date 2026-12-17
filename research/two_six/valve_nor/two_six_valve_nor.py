"""Compare simultaneous raw Rule 30 taps to drive a physical NOR gate.

All five transfers run in the same order for every input. The output
cell follows its own physical evolution while the last three transfers
compare other taps. The scanner and the carry dividers are external.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.two_ray.overview.two_ray_stored import decode, program
from research.two_six.overview.two_six import gate as digit, initial, select
from research.two_six.log.two_six_log import DEFAULT_RAYS, _room, bits
from research.two_six.valve.two_six_valve import Reply
from research.two_six.valve_alu.two_six_valve_alu import after
from research.two_six.valve_archive.two_six_valve_archive import receive
from research.two_six.valve_learn.two_six_valve_learn import Divider, Port, Reader, travel, wait
from research.two_six.valve_loader.two_six_valve_loader import patch


class Result(NamedTuple):
    port: Port
    times: tuple


def logical(port, i, reference=0):
    return port.row.read(port.taps[i]) ^ port.row.read(port.taps[reference])


def gate(port, i, x, y, reference=0):
    """NOR on a known line. A fresh pair of rays occupies i and i+1."""
    if not (0 <= x < i and 0 <= y < i and 0 <= reference < i and i+1 < port.width):
        raise ValueError("both sources and the reference must precede the fresh pair")
    times = []
    for dest, source in ((i, reference), (i+1, reference), (i, x), (i, y), (i, reference)):
        flight = receive(port, dest, source)
        port = port._replace(row=flight.row, now=port.now+flight.ticks)
        times.append(flight.ticks)
    return Result(port, tuple(times))


def allocate(reader, port, x, y, reference=0):
    """Discover the next two taps while keeping the old phase."""
    i = port.width
    if i < 1:
        raise ValueError("need a reference")
    _room(i+2, reader.limit)
    while len(reader.sites) < i+2:
        reader.discover()
    if len(reader.sites) != i+2 or reader.sites[:i] != port.taps:
        raise ValueError("scanner must extend the line")
    row = port.row
    now = port.now
    site = port.taps[-1]
    delay = max(0, reader.now+reader.sites[-1]+2-now)
    if delay:
        clock = Divider(site, i-1, row.read(site))
        row, ready = travel(row, clock, delay)
        now += delay
        if not ready:
            row, dt, _ = wait(row, clock)
            now += dt
    return gate(Port(row, reader.sites, i+2, now), i, x, y, reference)


# A five-gate XOR circuit. The right side of each pair is a tap index.
XOR = ((1, 2), (1, 4), (2, 4), (6, 8), (10, 10))


def circuit(row, first, gates=XOR, max_rays=DEFAULT_RAYS):
    """Use the first three taps of the specified physical phase as inputs."""
    reader = Reader(row, max_rays)
    for _ in range(3):
        reader.discover()
    port = Port(after(row, first), reader.sites, 3, first)
    yield port
    for x, y in gates:
        port = allocate(reader, port, x, y).port
        yield port


def record(table, entry, blank=False):
    """The finite bit vector used by Nor.Register, omitting the reference."""
    q, ds = entry
    pc = tuple(int(j == q) for j in range(len(table)-1))
    return program(table)+pc+(int(not blank and table[q] == ("halt",)),)+bits(ds)


def key(table, state):
    entry = initial(table, state)
    return (0,)*len(table)+(1,)+(0,)*len(entry[1])+(1,)+record(table, entry, blank=True)


def compile_row(table, state, cells=96):
    return patch(key(table, state), cells)


def outputs(m, vector):
    """Oracle for the fixed truth-table schema. No physical ticks here."""
    h = (m+1)*(4+2*m)
    start = h+m+1
    if len(vector) < start+3 or (len(vector)-start) % 3:
        raise ValueError("incomplete vector")
    # All control wires and the low digit are shared by the formulas.
    table = decode(vector[:h])
    q = (vector[h:h+m]+(1,)).index(1)
    ds = vector[start:]+(0,)*6

    def read(j):
        return sum(ds[3*j+b] << b for b in range(3))

    q1, mode = select(table, q, read(0))
    digits = tuple(digit(mode, read(j-1) if j else 0, read(j), read(j+1))
                   for j in range((len(vector)-start)//3+1))
    return record(table, (q1, digits))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--cells", type=int, default=96)
    parser.add_argument("--phase", type=int, default=0)
    args = parser.parse_args()
    row = Reply(1, args.cells)
    ports = tuple(circuit(row, args.phase))
    print("inputs", logical(ports[0], 1), logical(ports[0], 2))
    for port in ports[1:]:
        print("tap", port.width-1, "tick", port.now, "bit", logical(port, port.width-1))
    print("XOR", logical(ports[-1], 12))


if __name__ == "__main__":
    main()
