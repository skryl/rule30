"""Physical crossing and all 256 two-bit operations on one Rule 30 orbit."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool import spindle_axle_dial_meter_west_loop as loop
from research.track.spool import spindle_axle_dial_meter_west_quad as quad

ROTATION = (1, 3, 0, 2)
# Each entry prepends a pulse word then retreats this many pairs.
# The empty word separates the transfer's inner and outer relays.
CROSS = (("33332033122122021310031233312", 3), ("", 7),
         ("333331030310030", 3), ("0200220010012", 0), ("0310300", 4))
SHORT = (64, 34)
FULL = (240, 116)


class Board(NamedTuple):
    row: Row
    steps: tuple[tuple[int, int], ...]
    time: int = 0
    source: tuple[int, int] | None = None


class Trace(NamedTuple):
    engine: str
    mark: int | None
    states: tuple[int, ...]
    copies: tuple[int, ...]
    transfers: tuple[tuple[int, ...], ...]
    terminal: tuple[int, int, int]


def encode(values):
    if len(values) != 4 or any(v not in range(4) for v in values):
        raise ValueError("expected four outputs in 0..3")
    return sum(v << (2*i) for i, v in enumerate(values))


def table(key):
    if key == "turn":
        return ROTATION
    if key not in range(256):
        raise ValueError("expected a byte or turn")
    return tuple((key >> (2*i)) & 3 for i in range(4))


def parse(text):
    if text == "turn":
        return text
    if text in ("swap", "hold"):
        return encode((0, 2, 1, 3) if text == "swap" else (0, 1, 2, 3))
    key = int(text, 0)
    table(key)
    return key


@lru_cache(maxsize=1)
def plans():
    """Solve the constant four-state synthesis problem independent of the data."""
    wide = [quad._then(a, b) for a in quad.ACTIONS for b in quad.ACTIONS]
    wide.extend([quad.ACTIONS[7], (0, 0, 2, 2)])
    chosen = {(0, 1, 2, 3): ()}
    for options in (wide, quad.ACTIONS, (ROTATION,), wide, quad.ACTIONS, (ROTATION,), wide):
        nxt = {}
        for a, code in chosen.items():
            for i, b in enumerate(options):
                nxt.setdefault(quad._then(a, b), code+(i,))
        chosen = nxt
    assert len(chosen) == 256
    return tuple(chosen[table(k)] for k in range(256))


def legs(key):
    if key == "turn":
        yield from CROSS
        return
    table(key)
    for kind, k in zip("baxbaxb", plans()[key], strict=True):
        if kind == "x":
            yield from CROSS
        elif kind == "a":
            yield quad.RAW[k], 3
        else:
            words = ((quad.RAW[k//8], quad.RAW[k%8]) if k < 64 else quad.AUXILIARY[k-64])
            for word in words:
                yield word, 3


def west(code):
    """Synthesize only the exact finite input cone, without the initial state."""
    p = b""
    for key in reversed(code):
        for word, pairs in reversed(tuple(legs(key))):
            p = bytes(map(int, word)) + p
            for _ in range(pairs):
                p = loop._drive(p)[:-1]
    patch = []
    while p:
        patch.append(f"{p[0]:02b}")
        p = loop._drive(p)[:-1]
    return "".join(patch)[::-1]


def schedule(code):
    return tuple(SHORT if k == "turn" else FULL for k in code)


def finite(code, initial=0):
    patch = west(code)
    return Board(Row(patch + quad.literal(initial), 1-len(patch)), schedule(code))


def linked(word, payload, code, low=0, *, ordinal=0, pos=0, scale=1):
    if low not in (0, 1):
        raise ValueError("linked mode uses one literal low bit")
    x = loop._source(word, payload, (), ordinal, pos, scale, lambda _: (west(code), "0"),
                     quad.literal(low)[:-1])
    return Board(x.row, schedule(code), x.time, x.source)


def observe(board, *, flip=None, backend="auto"):
    """Sample literal cells on a prearranged schedule, without the truth tables.

    A separate diagnostic edit may toggle one high bit entering a slot
    or the earlier mark feeding the linked board.
    """
    if flip == "source" and board.source is None:
        raise ValueError("a source edit needs a linked board")
    if flip not in (None, "source") and flip not in range(len(board.steps)):
        raise ValueError("expected index of the slot receiving the diagnostic edit")
    queries = [(*board.source, 1)] if board.source else []
    edit = board.source if flip == "source" else None
    t, j = board.time, -board.time
    for i, (dt, shift) in enumerate(board.steps):
        queries.extend((t, j+k, 1) for k in (8, 10, 16))
        if flip == i:
            edit = t, j+16
        if (dt, shift) == SHORT:
            queries.extend((t+a, j+b-a, 1) for a, b in ((29, 28), (38, 30), (44, 34), (44, 39)))
        t += dt
        j += shift-dt
    queries.extend((t, j+k, 1) for k in (8, 10, 16))
    assert min(i-u for u, i, _ in queries) >= board.row.start
    engine, raw = sample(board.row, queries, backend=backend, flip=edit)
    bits = iter(map(int, raw))
    mark = next(bits) if board.source else None
    states, copies, transfers = [], [], []
    for step in (*board.steps, None):
        lo, copy, hi = next(bits), next(bits), next(bits)
        states.append(lo+2*hi)
        copies.append(copy)
        if step == SHORT:
            transfers.append(tuple(next(bits) for _ in range(4)))
    return Trace(engine, mark, tuple(states), tuple(copies), tuple(transfers), (t, j+8, j+16))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("commands", nargs="+", type=parse, metavar="command")
    parser.add_argument("--initial", type=int, default=0)
    parser.add_argument("--cycles", type=int, default=1)
    parser.add_argument("--linked", nargs=2, metavar=("WORD", "PAYLOAD"))
    parser.add_argument("--flip", help="test one high-bit edit at a slot index or 'source'")
    args = parser.parse_args()
    if args.cycles < 1:
        parser.error("cycles must be positive")
    program = args.commands * args.cycles
    x = (linked(*args.linked, program, args.initial) if args.linked
         else finite(program, args.initial))
    flip = int(args.flip) if args.flip not in (None, "source") else args.flip
    print(observe(x, flip=flip))
