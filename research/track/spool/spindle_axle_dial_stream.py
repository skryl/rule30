"""Run a literal periodic western control tape, with no exit or detector cap."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool import spindle_axle_dial as dial


class Stream(NamedTuple):
    row: Row
    mark: tuple[int, int]
    begin: int
    register: int


class Trace(NamedTuple):
    engine: str
    generated: str
    literals: str
    stored: str
    written: str
    states: str


def layout(word, payload, prefix=(), cycle=((6, 1),), *, ordinal=0, pos=0):
    """Make one infinite row, independently of the number of observations."""
    if not cycle:
        raise ValueError("a periodic stream must have at least one repeating record")
    b = dial.layout(word, payload, prefix, ordinal, pos)
    # Remove the 346-site exit of the finite bank. Row periods are indexed outward.
    stock = "".join(dial.record(f, d)[::-1] for f, d in cycle)
    x = Row(b.row.data[346:], b.row.start+346, stock, b.row.right)
    assert x.start == b.register-2644*len(prefix)
    return Stream(x, b.mark, b.begin, b.register)


def observe(board, count, *, change=None, backend="auto"):
    """Read the first count in-place updates and count+1 raw state cells."""
    if count < 0 or (change is not None and not -1 <= change < count):
        raise ValueError("need a nonnegative count and an existing control or source edit")
    requests = [(0, board.register-2644*i-1227, 1) for i in range(count)]
    requests.append((*board.mark, 1))
    flip = board.mark if change == -1 else None
    for i in range(count):
        t = board.begin+1752*i
        j = board.register-2644*i
        site = j-1227
        requests.extend(((t, j+t+8, 1), (t+816, site+t+816, 1), (t+821, site+t+821, 1)))
        if change == i:
            flip = t+821, site+t+821
    k = board.begin+1752*count
    requests.append((k, board.register-2644*count+k+8, 1))
    engine, raw = sample(board.row, requests, backend, flip=flip)
    windows = raw[count+1:]
    return Trace(engine, raw[count], "".join(raw[:count]), "".join(windows[1::3]),
                 "".join(windows[2::3]), "".join(windows[::3]))


def parse(record):
    f, d = record
    return int(f, 16), int(d)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("payload")
    parser.add_argument("--prefix", nargs="*", type=parse, default=())
    parser.add_argument("--cycle", nargs="+", type=parse, default=((6, 1),))
    parser.add_argument("--count", type=int, default=12)
    parser.add_argument("--change", type=int, help="flip one computed control, or -1 for the source")
    parser.add_argument("--ordinal", type=int, default=0)
    parser.add_argument("--pos", type=int, default=0)
    args = parser.parse_args()
    x = layout(args.word, args.payload, args.prefix, args.cycle, ordinal=args.ordinal, pos=args.pos)
    r = observe(x, args.count, change=args.change)
    print(r.engine, "generated", r.generated, "period", len(x.row.left))
    print("operands", r.literals, "at 816", r.stored, "at 821", r.written)
    print("controller", r.states)
