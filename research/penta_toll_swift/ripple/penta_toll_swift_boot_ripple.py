"""One-site NAND feedback and binary carry on the reflected Swift station."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.penta_toll_swift.overview.penta_toll_swift import PERIOD
from research.penta_toll_swift.bounce.penta_toll_swift_boot_down import REFLECT
from research.penta_toll_swift.bounce.penta_toll_swift_boot_packet import header
from research.penta_toll_swift.solo.penta_toll_swift_boot_solo import supply
from research.penta_toll_swift.ring.penta_toll_swift_ring import WARMUP, word
from research.general.rule30.rule30 import Row


class Result(NamedTuple):
    raw: str
    feedback: str
    sums: str
    sent: tuple
    processed: int
    pending: str
    counters: tuple
    overflow: tuple


def encode(n, width=None, complement=False):
    """Least significant bit first. A low after a digit ends the word."""
    if n < 0:
        raise ValueError("expected a natural number")
    if width is None:
        width = max(n.bit_length(), 1)
    if width < 1 or n.bit_length() > width:
        raise ValueError("counter does not fit the width")
    return "".join(str(((n >> i) & 1) ^ complement)+str(int(i+1 < width)) for i in range(width))


def east(sites):
    highs = set(sites)
    if any(i < 8 for i in highs):
        raise ValueError("sites must be east of the packet")
    return "".join(str(int(i in highs)) for i in range(8, max(highs, default=7)+1))


def measure(first, sites, pairs, backend):
    """The counter interpretation never enters this raw orbit calculation."""
    if pairs < 1:
        raise ValueError("expected a positive number of pairs")
    tail = east(sites)
    turns = pairs*2
    left = supply(turns, backend, REFLECT)
    row = Row(left+header(1, int(first))+tail, -len(left))
    points = [(j*PERIOD, 0, 8) for j in range(turns+1)]
    points += [(j*PERIOD-WARMUP, 208, 13) for j in range(1, turns+1)]
    points += [(j*PERIOD+k, i, 1) for j in range(turns)
               for k, i in ((1, 5), (2, 5), (1, 2), (2, 3), (4, 3), (6, 0), (1, 3))]
    points.sort()
    assert min(i-t for t, i, _ in points) == row.start
    raw = dict(zip(points, sample(row, points, backend)[1], strict=True))
    reads, feedback, sums = "", "", ""
    sent, events = [], []
    q = 1
    for j in range(turns+1):
        t = PERIOD*j
        packet = raw[t, 0, 8]
        b = int(packet[4])
        assert packet == header(q, b) and packet[5] == str(q)
        if not j:
            assert packet[4] == first
        else:
            assert raw[t-WARMUP, 208, 13] == word(b, q)
            assert packet[5] == feedback[-1]
        if j == turns:
            break
        reads += packet[4]
        feedback += raw[t+1, 5, 1]
        sums += raw[t+2, 5, 1]
        assert feedback[-1] == str(1-q*b) and sums[-1] == str(q ^ b)
        if j % 2:
            a, c, d, e = (raw[t+k, i, 1] for k, i in ((1, 2), (2, 3), (4, 3), (6, 0)))
            assert (a, c, d, e) == (str(q*b), str(1-q), str((1-q)*(1-b)), str(1-b))
            assert raw[t+1, 3, 1] == str(b)
            marker = (a+c+d).replace("0", "")+"0"*int(e)
            sent.append(sums[-2]+marker)
            if d == "1":
                events.append(t+4)
        q = int(feedback[-1])
    return reads, feedback, sums, tuple(sent), tuple(events)


def trial(n, sites, *, pairs=5, backend="auto", down=False, width=None):
    """Check successive increments or decrements after measurement."""
    seed = encode(n, width, down)
    reads, feedback, sums, sent, events = measure(seed[0], sites, pairs, backend)
    pending = seed
    counters = [n]
    processed = 0
    for j, pulse in enumerate(sent):
        if pending[:2] != reads[2*j:2*j+2]:
            break
        pending = pending[2:]+pulse
        processed += 1
        if reads[2*j+1] == "0":
            assert feedback[2*j+1] == "1"
            if down and counters[-1] == 0:
                assert (2*j+1)*PERIOD+4 in events
                break
            counters.append(counters[-1]+(-1 if down else 1))
            assert pending == encode(counters[-1], len(pending)//2, down)
    return Result(reads, feedback, sums, tuple(sent), processed, pending, tuple(counters), tuple(events))


def shared(x, y, sites, *, pairs=None, backend="auto"):
    """For X+Y = 2**width−1 the two counters fit in one word."""
    total = x+y
    width = total.bit_length()
    if min(x, y) < 0 or width == 0 or total+1 != 1 << width:
        raise ValueError("the two counters must sum to one less than a power of two")
    limit = width*(x+1)
    count = limit if pairs is None else min(limit, pairs)
    result = trial(y, sites, pairs=count, width=width, backend=backend)
    states = tuple((max(total-v, 0), v) for v in result.counters)
    for a, b in states:
        if b <= total:
            assert encode(a, width, True) == encode(b, width)
    for j in range(result.processed):
        assert ((2*j+1)*PERIOD+4 in result.overflow) == (j+1 == limit)
    if result.processed == limit:
        assert states[-1] == (0, total+1) and result.pending == encode(total+1)
    return result._replace(counters=states)


def total(x, y, sites, *, pairs=None, backend="auto"):
    """Encode the total in the width, with X in complemented digits."""
    if min(x, y) < 0:
        raise ValueError("expected nonnegative counters")
    width = x+y+1
    result = shared(x, (1 << width)-1-x, sites, pairs=pairs, backend=backend)
    states = tuple((a, width-1-a) if v < 1 << width else (0, width)
                   for a, v in result.counters)
    assert states[0] == (x, y)
    return result._replace(counters=states)


def move(x, y, sites, *, pairs=None, width=None, backend="auto"):
    """Y is direct, X complemented. The loop is incY, decX 0."""
    if min(x, y) < 0:
        raise ValueError("expected nonnegative counters")
    wy = (x+y+1).bit_length()
    right = encode(x, width, True)
    wx = len(right)//2
    seed = encode(y, wy)+right
    if pairs is None:
        pairs = (wx+wy)*(x+1)
    reads, feedback, sums, sent, events = measure(seed[0], sites, pairs, backend)
    pending = seed
    counters = [(x, y)]
    processed = 0
    for j, pulse in enumerate(sent):
        if pending[:2] != reads[2*j:2*j+2]:
            break
        pending = pending[2:]+pulse
        processed += 1
        t = (2*j+1)*PERIOD+4
        if processed % (wx+wy) == 0:
            prev, total = counters[-1]
            assert (t in events) == (prev == 0)
            counters.append((max(prev-1, 0), total+1))
            if not prev:
                break
            assert pending == encode(total+1, wy)+encode(prev-1, wx, True)
        else:
            assert t not in events
    return Result(reads, feedback, sums, sent, processed, pending, tuple(counters), events)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("sites", type=int, nargs="*")
    parser.add_argument("--pairs", type=int)
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument("--down", action="store_true")
    modes.add_argument("--move", type=int, metavar="Y")
    modes.add_argument("--shared", type=int, metavar="Y")
    modes.add_argument("--total", type=int, metavar="Y")
    parser.add_argument("--width", type=int)
    args = parser.parse_args()
    if args.total is not None:
        if args.width is not None:
            parser.error("the width equals X+Y+1")
        print(total(args.n, args.total, args.sites, pairs=args.pairs))
    elif args.shared is not None:
        if args.width is not None:
            parser.error("the shared width is fixed by X+Y")
        print(shared(args.n, args.shared, args.sites, pairs=args.pairs))
    elif args.move is None:
        count = 5 if args.pairs is None else args.pairs
        print(trial(args.n, args.sites, pairs=count, down=args.down, width=args.width))
    else:
        print(move(args.n, args.move, args.sites, pairs=args.pairs, width=args.width))
