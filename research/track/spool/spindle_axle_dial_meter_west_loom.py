"""Indefinitely repeating arithmetic on a single ultimately periodic row."""

from argparse import ArgumentParser
from itertools import islice
from typing import NamedTuple

from research.general.rule30.rule30 import Row
from research.track.spool import spindle_axle_dial_meter_west_loop as loop


class Board(NamedTuple):
    row: Row
    widths: tuple[int, ...]
    limit: int | None
    time: int = 0
    source: tuple[int, int] | None = None


def states(code):
    """Westbound pulse synthesis. No arithmetic results or flags as inputs."""
    if not code:
        raise ValueError("the repeating block must be nonempty")
    d = 3 * len(code)
    period = sum(9+6*a.width for a in code)
    # One block forces its first period-d pairs regardless of continuation.
    # Two suffice because every instruction costs at least 15 ticks.
    state = bytes(map(int, loop.wire(code*2)[:period]))
    while True:
        yield state
        # If p is this stream then p[period:] = D^d p. The same law
        # holds one pair farther west by commutation with D.
        more = state[:d+1]
        for _ in range(d):
            more = loop._drive(more)[:-1]
        state = loop._drive(state+more)[:-1]


def _board(code, pairs, cut, flag, limit):
    if flag not in (0, 1):
        raise ValueError("expected a binary initial flag")
    # High bit on ray 0. Left period extends in order of decreasing sites.
    digits = "".join(f"{x:02b}" for x in pairs)
    left = digits[2*cut:] or "0"
    patch = digits[:2*cut][::-1]+"0000110"+str(int(flag))
    return Board(Row(patch, 1-2*cut, left), tuple(a.width for a in code), limit)


def install(code, flag=0, *, bound=100000):
    """Make the complete infinite row. The bound limits preparation memory."""
    seen, pairs = {}, []
    for state in islice(states(code), bound+1):
        if state in seen:
            return _board(code, pairs, seen[state], flag, None)
        seen[state] = len(pairs)
        pairs.append(state[0])
    raise ValueError("period search exhausted, increase the bound or use crop")


def crop(code, cycles, flag=0):
    """The same row restricted to the causal cone for a finite replay."""
    if cycles <= 0:
        raise ValueError("expected a positive cycle count")
    n = cycles*sum(9+6*a.width for a in code) + 1
    return _board(code, (s[0] for s in islice(states(code), n)), n, flag, cycles)


def _before(period, shift, ticks, n):
    """Reconstruct a cyclic western predecessor with a checked sync margin.

    Bit i is the physical site i farther west, and V in this orientation
    reads i, i+1, i+2. Simultaneously test every inverse start offset for
    every candidate two-cell seed at each phase. This optional short
    construction need not succeed on a general block.
    """
    size = len(period)
    mask = (1 << size)-1

    def rot(y, k):
        k %= size
        return (y >> k) | ((y << (size-k)) & mask)

    seed = y = int(period[::-1], 2)
    margin = 2
    for j in range(ticks):
        if j == (-n) % ticks:
            ready = rot(y, -((n+ticks-1)//ticks)*shift)
        pairs = [(a, b) for a in (0, mask) for b in (0, mask)]
        for length in range(1, min(size*2, 1024)+1):
            edge = rot(y, length-1)
            pairs = [(edge ^ (a | b), a) for a, b in pairs]
            if len(set(pairs)) == 1:
                margin = max(margin, length)
                break
        else:
            raise ValueError("no short inverse synchronization, use crop")
        y = rot(y, 2) ^ (rot(y, 1) | y)
    if y != rot(seed, shift):
        raise ValueError("periodic tail fails the translation law")
    return f"{ready:0{size}b}"[::-1], margin


def linked(word, payload, code, *, ordinal=0, pos=0, scale=1, bound=100000, clip=None):
    """Launch the recurring arithmetic directly on the signed-source row."""
    base = install(code, bound=bound) if clip is None else crop(code, clip)
    ticks = sum(9+6*a.width for a in code)

    def western(n):
        prefix = base.row.data[:-8]
        if clip is not None:
            return prefix, "0"
        wall = base.row.left
        before, margin = _before(wall, 6*len(code), ticks, n)
        size = (margin-2)*n
        extension = (wall*(size//len(wall)+1))[:size][::-1]
        offset = (size+2*n) % len(wall)
        return extension+prefix, before[offset:]+before[:offset]

    result = loop._source(word, payload, code, ordinal, pos, scale, western)
    return Board(result.row, result.widths, clip, result.time, result.source)


def observe(board, cycles, *, flip=None, backend="auto"):
    if cycles <= 0 or (board.limit is not None and cycles > board.limit):
        raise ValueError("cycle count out of range")
    view = loop.Board(board.row, board.widths*cycles, board.time, board.source)
    return loop.observe(view, flip=flip, backend=backend)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("code", nargs="+", type=loop.parse, metavar="width:a:b[:invert]")
    parser.add_argument("--cycles", type=int, default=16)
    parser.add_argument("--flag", type=int, default=0)
    parser.add_argument("--bound", type=int, default=100000)
    parser.add_argument("--crop", action="store_true")
    parser.add_argument("--linked", nargs=2, metavar=("WORD", "PAYLOAD"))
    parser.add_argument("--flip", type=lambda s: s if s == "source" else int(s))
    args = parser.parse_args()
    if args.linked:
        if args.flag:
            parser.error("linked mode gets the flag from the source")
        x = linked(*args.linked, args.code, bound=args.bound, clip=args.cycles if args.crop else None)
        print("signal", x.source, "start", x.time, "length", len(x.row.data))
    elif args.crop:
        x = crop(args.code, args.cycles, args.flag)
        print("finite cone only")
    else:
        x = install(args.code, args.flag, bound=args.bound)
        print("west preperiod", 1-x.row.start, "period", len(x.row.left))
    print(observe(x, args.cycles, flip=args.flip))
