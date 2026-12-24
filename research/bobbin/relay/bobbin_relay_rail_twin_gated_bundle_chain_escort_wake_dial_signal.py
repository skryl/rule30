"""A fixed ray synchronized by actual turns, with an explicit false hit.

The native replay here samples the edge only. The clock dates of the small
case are calculated in advance, separately from the five raw eastern cells.
"""

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_wake_dial import (
    dimensions, periodic,
)
from research.general.orbits.orbits import sample


def tag(table, pc):
    return 2*pc + int(table[pc] == "halt")


def padded(table):
    def lift(ins):
        if ins == "halt":
            return ins
        op, *targets = ins
        return (op, *(tag(table, q) for q in targets))
    return tuple(lift(ins) for ins in table for _ in range(2))


def encode(table, state, factor=13):
    pc, x, y = state
    if factor < 13 or factor%6 != 1 or min(x, y) < 0:
        raise ValueError("invalid configuration or inert factor")
    return tag(table, pc)+2*len(table)*(factor*(2**x)*(3**y)-12)


def expected(t):
    return (t+7)%8 in (2, 4, 5, 7)


def replay(backend="auto"):
    g = 14
    lines = ((6, 1), None, None, None)
    row = periodic(g, lines, 0)
    turn = 3*dimensions(g, len(lines))[1]
    dates = [base+t for base in (0, turn) for t in range(8)]
    name, raw = sample(row, [(t, 12182+t, 5) for t in dates], backend)
    bits = "".join(packet[0] for packet in raw)
    if any((v == "1") != expected(t) for v, t in zip(bits, dates)):
        raise RuntimeError("unexpected phase of the raw ray")
    if bits[0] != "1" or bits[4] != "0" or bits[8] != "0":
        raise RuntimeError("expected a live turn, a stray low and a terminal low")
    return name, turn, turn+7, bits


if __name__ == "__main__":
    print(replay())
