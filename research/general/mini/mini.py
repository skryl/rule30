"""A 28-tick stored-target stage on one periodic Rule 30 background."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.packet_target.packet_target import advance, hstep, program, realize, reverse_keys
from research.general.packet_supply.packet_supply import state

COMMANDS = tuple(bytes(map(int, w)) for w in ("3012102", "3202332"))
WARM = ((1, 2), (2, 0))
DRIVER = bytes(map(int, "331000200221"))
ROUTE = (1, 2, 0, 0, 0)
WIDTH = 40
TICKS = 28
END = (1, 1)


def entry(record, tail):
    b, d = record
    if b not in (0, 1) or d not in (0, 1):
        raise ValueError("expected binary pairs")
    delayed = reverse_keys(tail, (2,)+ROUTE)
    armed = bytes((2+d,)) + DRIVER + delayed
    return COMMANDS[b] + reverse_keys(armed, WARM[b])


def header(record, x):
    if x not in (0, 1):
        raise ValueError("expected a bit")
    word = bytes((2, 3, 2+x))+entry(record, bytes((3,)))[1:]
    return advance(realize(word), 2)


def extend(head, count, rest=None):
    """Undo a translated 28-tick return, one more left cell at a time."""
    a, b, delay = state(head, TICKS, WIDTH)
    mask = (1 << TICKS)-1
    bits = bytearray()
    for i in range(count):
        if rest is None:
            later = delay >> (WIDTH-1)
        else:
            later = (rest >> (count-1-i)) & 1
        flips = a | b
        bit = later ^ (flips.bit_count() & 1)
        bits.append(48+bit)
        col = (flips << 1) | bit
        for shift in (1, 2, 4, 8, 16):
            col ^= col << shift
        a, b = col & mask, a
        delay = ((delay << 1) | bit) & ((1 << WIDTH)-1)
    return (head << count) | (int(bits, 2) if count else 0)


def prepare(records, count, initial=1):
    """Pack the exact row, with the physical site zero offset returned."""
    if initial not in (0, 1) or count < 0:
        raise ValueError("expected a nonnegative count and a binary input")
    slots = max(len(records)+1, count, 1)
    tail = slots-len(records)
    row = extend(header(END, 1), WIDTH*(tail-1))
    for record in reversed(records):
        row = extend(header(record, 1), WIDTH*tail, row)
        tail += 1
    origin = 3+WIDTH*slots
    return row ^ ((1-initial) << (origin-2)), origin


class Event(NamedTuple):
    stage: int
    tick: int
    site: int
    x: int
    b: int
    coded: int
    old: int
    result: int
    written: int
    incoming: int


def replay(records, count, initial=1, change=None):
    if change is not None and (change[0] not in range(count) or change[1] not in (0, 1)):
        raise ValueError("expected a stage and a replacement bit")
    row, origin = prepare(records, count, initial)
    x = initial
    for k in range(count):
        j = origin-2-WIDTH*k
        b, d = records[k] if k < len(records) else END
        assert (row >> j) & 1 == x
        row = hstep(row)
        control = (row >> (j-3)) & 1
        assert control == b
        row = advance(row, 6)
        target = j-14
        coded = (row >> target) & 1
        assert coded == (d ^ b)
        row = advance(row, 2)
        old = (row >> target) & 1
        assert old == d
        row = hstep(row)
        result = (row >> target) & 1
        assert result == (d ^ (x & b))
        if change is not None and k == change[0]:
            row ^= (result ^ change[1]) << target
        written = (row >> target) & 1
        row = advance(row, 18)
        incoming = (row >> (j-WIDTH)) & 1
        assert incoming == written
        yield Event(k, 28*k, -2-12*k, x, control, coded, old, result, written, incoming)
        x = incoming


def witness():
    """Recover the finite witness and the period from one record."""
    v = extend(header(END, 1), 25688+11510*2-46)
    # The retained prefix ends at site -25685 and starts at site 2.
    patch = v >> 23020
    tile = v & ((1 << 11510)-1)
    assert (v >> 11510) & ((1 << 11510)-1) == tile
    assert (advance(v, 28) ^ (v >> 40)) & ((1 << 48662)-1) == 0
    assert hstep(tile | (tile << 11510)) & ((1 << 11510)-1) == (
        (tile | (tile << 11510)) >> 9045) & ((1 << 11510)-1)
    return patch, tile


def first_change(records=(), initial=1, skip=0):
    """Observe the first activation of a far target ray and its long effects."""
    if skip < 0:
        raise ValueError("expected a nonnegative number of extra cycles")
    x = initial
    for b, d in records:
        x = d ^ (x & b)
    a = len(records) + (1-x) + 2*skip
    k = a+642
    row, origin = prepare(records, k+2, initial)
    _, tile = witness()
    i = -16-40*k
    p = origin+i
    first = 28*a+9
    for t in range(first+1):
        bit = (row >> p) & 1
        reference = (tile >> ((i+48705+9045*t) % 11510)) & 1
        assert (bit != reference) == (t == first)
        if t < first:
            row = hstep(row)
    changed = row ^ (1 << p)
    yield first, i+first, bit, reference
    t = first
    for target, ray in ((28*k+10, i), (28*k+28, i-26), (28*k+38, i-40)):
        row = advance(row, target-t)
        changed = advance(changed, target-t)
        ordinary = (row >> (origin+ray)) & 1
        other = (changed >> (origin+ray)) & 1
        assert ordinary != other
        yield target, target+ray, ordinary, other
        t = target


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pairs", nargs="?", default="10110110")
    parser.add_argument("--count", type=int, default=10)
    parser.add_argument("--initial", type=int, choices=(0, 1), default=1)
    parser.add_argument("--change", nargs=2, type=int, metavar=("STAGE", "BIT"))
    parser.add_argument("--fresh", action="store_true")
    args = parser.parse_args()
    if args.fresh:
        data = program(args.pairs) if args.pairs else ()
        print(" tick     site   ordinary    changed")
        for event in first_change(data, args.initial):
            print("{:5} {:8} {:10} {:10}".format(*event))
        raise SystemExit
    try:
        events = list(replay(program(args.pairs) if args.pairs else (),
                             args.count, args.initial, args.change))
    except ValueError as error:
        parser.error(str(error))
    print("stage  tick   site   x   b   coded   old   result   written   next")
    for event in events:
        print("{:5} {:5} {:6} {:3} {:3} {:7} {:5} {:8} {:9} {:6}".format(*event))
