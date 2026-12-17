"""A finite Rule 30 row compiler on period-15 stock and raw 00 replay.

A ternary map '201' sends 0 to 2, 1 to 0 and 2 to 1. State words
in increasing site order are 000, 001, 011. The initial ternary
state is 1 if the literal three-site MUX is true, otherwise 2.
"""
from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from research.general.orbits.orbits import sample
from research.general.packets.relay import evolve
from research.general.rule30.rule30 import Row, binary

STOCK = "010110100111100"
STATES = ("000", "001", "011")
SELECT = 0x11E
OPS = {0x80: "001", 0x85: "210", 0x1BA: "002", 0x1F1: "120"}
ALL = OPS | {SELECT: "212"}


def _table():
    result = {}
    for triple in product(OPS, repeat=3):
        labels = "012"
        for op in triple:
            labels = "".join(OPS[op][int(value)] for value in labels)
        result.setdefault(labels, triple)
    if len(result) != 27:
        raise AssertionError("incomplete instruction table")
    return result


EMIT = _table()


def script(maps):
    """Load the gate and pad by SELECTs so both tails have fixed phase."""
    if any(f not in EMIT for f in maps):
        raise ValueError("each map needs three trits")
    ops = tuple(op for f in maps for op in EMIT[f])
    return (SELECT,) + ops + (SELECT,) * (4 - len(ops) % 5)


def stock(start, length):
    return "".join(STOCK[(start + j) % 15] for j in range(length))


def _panel(data, start):
    return Row(data, start, stock(start - 15, 15)[::-1], stock(start + len(data), 15))


def stream(pairs):
    """A finite sequence of pairs at 17+15j, followed by the idle pair 01."""
    if any(p not in ("00", "01", "10", "11") for p in pairs):
        raise ValueError("expected binary pairs")
    return _panel("".join(p + stock(19, 13) for p in pairs), 17)


def mux(pins):
    if len(binary(pins)) != 3:
        raise ValueError("expected three raw input bits")
    return int(pins[0] if pins[1] == "1" else pins[2])


@lru_cache(maxsize=4096)
def _inverse(pins):
    # The remaining twelve sites of the six-tick cone.
    return evolve(pins << 1, 6) & 1


def field(ops):
    """Work backwards from the final stock. No operands enter this method."""
    width = 36 * len(ops)
    desired = int(stock(2 - width, width)[::-1], 2)
    for cmd in reversed(ops):
        value = cmd
        for j in range(width - 1, -1, -1):
            b = ((desired >> j) & 1) ^ _inverse(value & 4095)
            value = (value << 1) | b
        width += 9
        desired = value
    return f"{desired:0{width}b}"[::-1]


@dataclass(frozen=True)
class Board:
    row: Row
    maps: tuple
    commands: tuple
    launch: int
    deadline: int


def program(maps, pins, east=""):
    """Change only sites 2 through launch+2, plus optional arbitrary east."""
    mux(pins)
    maps = tuple(maps)
    ops = script(maps)
    r = len(ops) // 5
    row = _panel(field(ops) + pins + binary(east), 2)
    return Board(row, maps, ops, 225 * r + 2, 450 * r + 5)


@dataclass(frozen=True)
class Trace:
    packets: tuple
    gates: tuple
    column: str
    hits: tuple


def replay(board, *, backend="auto", extra=0, edit=None, flip=False):
    """Inspect all commands, every six-tick copy and every sensor sample.

    edit=(j,q) replaces the token after j commands by state q. flip
    reverses the generated final MUX voltage in a separate diagnostic.
    """
    if extra < 0:
        raise ValueError("expected a nonnegative extension")
    m = len(board.commands)
    if edit is not None and (edit[0] not in range(1, m + 1) or edit[1] not in range(3)):
        raise ValueError("unknown command boundary or token")
    windows = [(t, 0, 1) for t in range(board.deadline + extra + 2)]
    windows.extend((6 * j, board.launch - 3 * j, 3) for j in range(m + 1))
    windows.extend((6 * j + 4, board.launch - 3 * j, 1)
                   for j in range(m, board.launch // 3 + 1))
    windows.sort()
    changes = []
    if edit is not None:
        j, token = edit
        start = board.launch - 3 * j
        _, (word,) = sample(board.row, [(6 * j, start, 3)], backend)
        changes.extend((6 * j, start + i) for i in range(3) if word[i] != STATES[token][i])
    if flip:
        changes.append((6 * m + 4, board.launch - 3 * m))
    _, raw = sample(board.row, windows, backend, flips=changes)
    packets = tuple(s for (_, _, w), s in zip(windows, raw) if w == 3)
    column = "".join(s for (_, i, _), s in zip(windows, raw) if not i)
    gates = tuple(int(s) for (_, i, w), s in zip(windows, raw) if w == 1 and i)
    hits = tuple(j for j in range(len(column) - 1) if column[j:j + 2] == "00")
    state = 1 if mux(packets[0]) else 2
    for j in range(1, m + 1):
        if j > 1:
            state = int(ALL[board.commands[j - 1]][state])
        if packets[j] != STATES[state]:
            raise AssertionError((j, packets[j], state))
        if edit and edit[0] == j:
            state = edit[1]
    expected = int(state == 1)
    if gates[0] != expected or any(g != (expected ^ flip) for g in gates[1:]):
        raise AssertionError(("wrong generated voltage", gates, state))
    early = tuple(j for j in hits if j <= board.deadline)
    if early != ((board.deadline,) if expected ^ flip else ()):
        raise AssertionError(("wrong report", early, state))
    return Trace(packets, gates, column, hits)


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pins")
    parser.add_argument("maps", nargs="*")
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--flip", action="store_true")
    parser.add_argument("--edit", type=int, nargs=2, metavar=("COMMAND", "TOKEN"))
    args = parser.parse_args()
    board = program(args.maps, args.pins)
    trace = replay(board, edit=args.edit, flip=args.flip, extra=args.extra)
    print("launch", board.launch, "deadline", board.deadline, "first 00", next(iter(trace.hits), None))
    print("pre-edit words", *trace.packets)
    print("voltage samples", len(trace.gates), "initial", trace.gates[0], "final", trace.gates[-1])
