"""A cyclic program of independent Rule 30 controls and stored targets.

The periodic data are compiled once. The same initial row supplies all
later records. A translated return extends the row to any desired depth.
"""
from argparse import ArgumentParser
from itertools import islice

from research.general.packet_target.packet_target import Event, SHIFT, TICKS, WIDTH, advance, encode, hstep, pair, program, realize


def prefix(records, initial=0):
    """Pack the prepared row on sites -3-482*m through 2, low site first."""
    if not records:
        raise ValueError("expected a nonempty program")
    # The first digit after these records is common to every command.
    word = encode(records, initial, (1,))[:3+WIDTH*len(records)]
    return advance(realize(word), 2)


def state(row, ticks, distance):
    """The first two time columns and a spatial shift register."""
    a = b = 0
    delay = row & ((1 << distance) - 1)
    for t in range(ticks):
        a |= (row & 1) << t
        b |= ((row >> 1) & 1) << t
        row = hstep(row)
    return a, b, delay


def continuation(records, initial=0):
    """Extend the same unbounded row to the left, nearest bit first.

    In coordinates moving right, the missing initial bit XOR the
    parity of all subsequent controls is the known translated bit.
    """
    distance, ticks = 2*WIDTH*len(records), TICKS*len(records)
    a, b, delay = state(prefix(records, initial), ticks, distance)
    space = (1 << distance) - 1
    time = (1 << ticks) - 1
    while True:
        controls = a | b
        bit = (delay >> (distance-1)) ^ (controls.bit_count() & 1)
        yield bit
        column = (controls << 1) | bit
        # Prefix XOR gives the remaining time samples on this ray.
        for k in range(ticks.bit_length()):
            column ^= column << (1 << k)
        a, b = column & time, a
        delay = ((delay << 1) | bit) & space


def prepare(records, count, initial=0):
    """Return row bits and bit index of physical site 0."""
    if count < 0:
        raise ValueError("negative record count")
    row = prefix(records, initial)
    extra = 2*WIDTH*max(0, count-len(records))
    if extra:
        bits = islice(continuation(records, initial), extra)
        row = (row << extra) | int("".join(map(str, bits)), 2)
    return row, 3+2*WIDTH*len(records)+extra


def replay(records, count, initial=0, change=None):
    """Run Rule 30 directly. Optionally replace one newly written site."""
    if change is not None and (change[0] not in range(count) or change[1] not in (0, 1)):
        raise ValueError("expected a stage and a replacement bit")
    row, origin = prepare(records, count, initial)
    x = initial
    for k in range(count):
        b, d = records[k % len(records)]
        marker = origin-2-2*WIDTH*k
        target = marker-456
        assert pair(row, marker) == 2+x
        row = advance(row, 70)
        operand = 1-(pair(row, marker-140) >> 1)
        assert operand == b
        row = advance(row, 158)
        old = (row >> target) & 1
        row = advance(row, 83)
        before = (row >> target) & 1
        assert old == before == d and pair(row, target) == 2+d
        row = hstep(row)
        computed = (row >> target) & 1
        assert computed == (before ^ (x & b))
        if change is not None and change[0] == k:
            row ^= (computed ^ change[1]) << target
        written = (row >> target) & 1
        row = advance(row, 18)
        incoming = (row >> (marker-2*WIDTH)) & 1
        assert incoming == written
        yield Event(k, TICKS*k, -2+SHIFT*k, x, operand, old, before,
                    computed, written, incoming)
        x = incoming


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pairs", nargs="?", default="111010")
    parser.add_argument("--count", type=int, default=10)
    parser.add_argument("--initial", type=int, choices=(0, 1), default=1)
    parser.add_argument("--change", nargs=2, type=int, metavar=("STAGE", "BIT"))
    args = parser.parse_args()
    try:
        events = list(replay(program(args.pairs), args.count, args.initial, args.change))
    except ValueError as error:
        parser.error(str(error))
    print("stage  tick   site   x   b   old   before   computed   written   next")
    for event in events:
        print("{:5} {:5} {:6} {:3} {:3} {:5} {:8} {:10} {:9} {:6}".format(*event))
