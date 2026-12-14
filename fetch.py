"""Select a stored operand after its original address is overwritten."""

from argparse import ArgumentParser
from typing import NamedTuple

WIDTH, TICKS = 458, 312
HEAD = 0x1949652
STOCK = 0x36594b6594965259496525949652d9652594b65949652d9652594b6594b65949652594b65949652594b65949652d96525949652d96525949652


def advance(row, ticks):
    for _ in range(ticks):
        row ^= (row >> 1) | (row >> 2)
    return row


def bit(row, j):
    return row >> j & 1


def put(row, j, v):
    return row ^ ((bit(row, j) ^ v) << j)


def encode(pairs, state=0):
    if state not in (0, 1):
        raise ValueError("expected a selector bit")
    row, origin = HEAD | (state << 25), 0
    for a, b in pairs:
        if a not in (0, 1) or b not in (0, 1):
            raise ValueError("expected pairs of bits")
        row = row << WIDTH | STOCK | (a << 191) | (b << 259)
        origin += WIDTH
    return row, origin


class Event(NamedTuple):
    stage: int
    tick: int
    state: int
    old_low: int
    old_high: int
    command: int
    selector: int
    new_low: int
    copy: int
    temporary: int
    restored: int
    result: int


def route(s, b, q, e, x, y):
    if e:
        return x & (s | (1-b) | (q & y))
    return (1-y) | ((1-s) & b & (1-q))


def replay(pairs, state=0, *, stored=None, command=None, selector=None, written=None,
           temporary=None):
    """Assignments consist of a stage index and one or two literal bits."""
    pairs = list(pairs)
    row, edge = encode(pairs, state)
    for option, size in ((stored, 3), (command, 2), (selector, 2), (written, 3),
                         (temporary, 2)):
        if option is None:
            continue
        if (len(option) != size or option[0] not in range(len(pairs))
                or any(x not in (0, 1) for x in option[1:])):
            raise ValueError("expected a stage index and binary data")
    row = advance(row, 15)
    events = []
    for i, (a, b) in enumerate(pairs):
        low, high, fresh = edge-267, edge-199, edge-234
        assert bit(row, edge+4) == state
        row = advance(row, 128)
        assert (bit(row, low), bit(row, high)) == (1-a, 1-b)
        row = advance(row, 1)
        assert (bit(row, low), bit(row, high)) == (a, b)
        if stored and stored[0] == i:
            _, a, b = stored
            row = put(put(row, low, a), high, b)
        row = advance(row, 8)
        assert row >> high & 7 == b + 2*state
        row = advance(row, 1)
        assert bit(row, high) == b ^ state
        if command and command[0] == i:
            row = put(row, high, command[1])
        q = bit(row, high)
        row = advance(row, 1)
        assert bit(row, high) == 1-q
        row = advance(row, 24)
        assert bit(row, fresh-4) == (state if b else q)
        if selector and selector[0] == i:
            row = put(row, fresh-4, selector[1])
        e = bit(row, fresh-4)
        row = advance(row, 1)
        assert (bit(row, low), bit(row, fresh)) == (1-a, 0)
        row = advance(row, 1)
        assert (bit(row, low), bit(row, fresh)) == (a, b & (1-(state & q)))
        if written and written[0] == i:
            _, x, y = written
            row = put(put(row, low, x), fresh, y)
        x, y = bit(row, low), bit(row, fresh)
        normal = q == b ^ state and e == state
        row = advance(row, 20)
        if normal:
            assert row >> low & 7 == (x ^ state) + 2*(state | y)
        row = advance(row, 1)
        if normal:
            assert bit(row, low) == x ^ ((1-state) & y)
        if temporary and temporary[0] == i:
            if not normal:
                raise ValueError("changing the intermediate answer needs the original controls")
            row = put(row, low, temporary[1])
        z = bit(row, low)
        row = advance(row, 4)
        if normal:
            assert row >> low & 7 == (1-(z ^ state)) + 2*(1-(state | (b & y))) + 4*state
        row = advance(row, 1)
        restored = bit(row, low)
        if normal:
            assert restored == z ^ (state | (b & y))
        row = advance(row, 121)
        edge -= WIDTH
        out = bit(row, edge+4)
        if normal:
            expected = x if state else ((1-y) & z) if x else 1-z
        else:
            expected = route(state, b, q, e, x, y)
        assert row >> (edge+4) & 15 == 8 + expected
        events.append(Event(i, 15+i*TICKS, state, a, b, q, e, x, y, z, restored, out))
        state = out
    return events


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pairs", nargs="+", choices=("00", "01", "10", "11"))
    parser.add_argument("--state", type=int, choices=(0, 1), default=0)
    for name in ("stored", "written"):
        parser.add_argument("--"+name, type=int, nargs=3, metavar=("STAGE", "A", "B"))
    for name in ("command", "selector", "temporary"):
        parser.add_argument("--"+name, type=int, nargs=2, metavar=("STAGE", "VALUE"))
    args = parser.parse_args()
    try:
        events = replay([tuple(map(int, w)) for w in args.pairs], args.state,
                        stored=args.stored, written=args.written,
                        command=args.command, selector=args.selector)
    except ValueError as exc:
        parser.error(str(exc))
    print("stage   tick    state   old   command   selector   new   temp   later   result")
    for z in events:
        print(f"{z.stage:5} {z.tick:6} {z.state:8}    {z.old_low}{z.old_high}"
              f" {z.command:9} {z.selector:10}    {z.new_low}{z.copy} {z.temporary:6} {z.restored:7} {z.result:8}")
