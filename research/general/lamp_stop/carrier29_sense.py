"""A live zero decision chooses one of two independent, unbounded count banks."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.lamp_stop import carrier29_counter as counter
from research.general.lamp_stop import carrier29_pair as pair
from research.general.lamp_stop import carrier29_rearm as reg
from research.general.lamp_stop.carrier29_twist import Banks, schedule, read
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


HEAD = reg.piece("01")
TAIL = reg.piece("001111", 8, 4)


class Observation(NamedTuple):
    engine: str
    pins: str
    visits: tuple
    counts: tuple


def setup(operands, payload):
    """Pack using only known clock histories. No projection of the incoming count."""
    pairs = operands.pairs()
    size = len(pairs)
    payload = reg.preload(0, 29*size, payload)
    for x, y in reversed(pairs):
        for bit in (y, x):
            payload = reg.preload(5, 488, payload)+counter.slot(int(bit), 0)
    payload = reg.preload(22*size+1, 1834*size+144, payload)
    payload += pair.field(operands.lines()+pair.RELEASE, 0)
    payload = reg.preload(9, 194, payload)+TAIL
    return reg.preload(1, 64, payload)+HEAD


def board(bits, banks):
    row = counter.board(bits)
    payload = ""
    for operands in reversed(banks):
        payload = setup(operands, payload)
    patch = reg.preload(23+5*len(bits), 6+488*len(bits), payload)
    return Row(patch+row.data, row.start-len(patch), row.left, row.right)


def observe(bits, banks, index=None, backend="auto"):
    """The optional raw edit at age 68 changes one cell after the pin is sampled."""
    banks = tuple(banks)
    if index is not None and not 0 <= index < len(banks):
        raise ValueError("bank index out of range")
    row = board(bits, banks)
    windows, visits, pins, results = set(), [], [], []
    n, t = counter.port(len(bits)), 6+488*len(bits)
    results.append(schedule(windows, n, t, len(bits), 4))
    for operands in banks:
        size = len(operands.positive)
        pin = (t+68, t+68-n-97, 1)
        windows.add(pin)
        pins.append(pin)
        group = tuple(schedule(windows, n+352+1244*i, t+258+917*i, i)
                      for i in range(2*size+1))
        visits.append(group)
        n += 551+3918*size
        t += 402+2839*size
        results.append(schedule(windows, n, t, 2*size, 4))
    windows = sorted(windows)
    edit = None if index is None else pins[index][:2]
    engine, data = sample(row, windows, backend, flip=edit)
    raw = dict(zip(windows, data))
    return Observation(engine, "".join(raw[k] for k in pins),
                       tuple(tuple(read(raw, options) for options in group) for group in visits),
                       tuple(read(raw, options, True).count for options in results))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits")
    parser.add_argument("banks", nargs="+", help="x,y with equal-length bit strings x and y")
    parser.add_argument("--flip", type=int, help="optional zero-based index of a decision pin")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    banks = [Banks(*s.split(",")) for s in args.banks]
    r = observe(args.bits, banks, args.flip, args.backend)
    print(r.engine, "decisions", r.pins, "counts", *r.counts)
    for bank, readings in zip(banks, r.visits):
        print(bank, *readings)


if __name__ == "__main__":
    main()
