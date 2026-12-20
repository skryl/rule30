"""An unbounded computed address selects table data and operations in Rule 30."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.general.grid_revisit.grid_revisit_phase_delay import MARKS
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.follow import hidden_tile_follow_phase as phase
from research.hidden_tile.follow import hidden_tile_follow_seek as seek
from research.hidden_tile.follow import hidden_tile_follow_unary as unary

WIDTH = 485418
BASE = 24126
TAPS = (551, 547, 542, 540, 532, 539, 536, 539, 534, 541, 539, 537, 544, 544, 545, 543, 544)


def _place(word, p=4):
    pieces = []
    for i, c in enumerate(map(int, word)):
        pieces.append(f"{phase.layers(c)[(p+13*i)%34]:0{phase.SPAN[c]}b}"[::-1])
    return "".join(reversed(pieces))


@cache
def _product(a, b):
    record = tuple(phase.instructions(a, b))
    return _place(record*73 + (0,)*20 + (1, 0)*9)


def slot(a, b, f, z):
    s = seek.cell(int(f))
    if z == "1":
        s = s[:seek.PIN]+"0"+s[seek.PIN+1:]
    return s+_product(a, b)


def pin(k):
    return BASE+WIDTH*k+seek.PIN


def site(k):
    if k < 1:
        raise ValueError("address zero is reserved")
    return -9966*k+TAPS[(2*k-1)%17]


def opcode(k):
    return -3924-9966*k


@cache
def _cell(op, n):
    p = (31+32*n)%34
    return f"{unary.fields(op)[p]:03789b}{phase.layers(1)[(p+19)%34]:01194b}"


def _tape(entries):
    for j, value in entries.items():
        if j < 1 or len(value) != 2 or value[0] not in "01" or value[1] not in unary.PLATES:
            raise ValueError("use a positive address with one data bit and one opcode")
    # Order is outward, toward more negative sites. The header
    # and program slots have no dependency on the eastern operands.
    end = 2*(1+max(entries, default=0))
    finite = []
    for i in range(end):
        op = entries.get(i//2, "0H")[1] if i%2 == 0 else entries.get(i//2+1, "0H")[0]
        finite.append(_cell(op, i%17))
    tail = "".join(_cell("H0"[i%2], i%17) for i in range(end, end+34))
    return "".join(finite)[::-1], tail


def install(a, b, stored, mask, entries):
    if len(binary(a)) != len(binary(b)) or len(binary(stored)) != len(binary(mask)):
        raise ValueError("supply equal operand lengths and equal stored and mask lengths")
    program, left = _tape(entries)
    read = f"{phase.layers(1)[18]:01194b}"[::-1]
    header = _place("01"*5+"1"*11+"0")
    n = max(len(a), len(stored))
    arguments = (s.ljust(n, "0") for s in (a, b, stored, mask))
    bank = "".join(slot(*values) for values in zip(*arguments, strict=True))
    return Row(program+read+header+bank, -1194-len(program), left, slot("0", "0", "0", "0"))


@dataclass(frozen=True)
class Report:
    engine: str
    through: int
    first_tick: int | None
    word: str | None
    readings: tuple[str, ...]


def replay(a, b, stored, mask, entries, *, count=1, backend="auto", flip=False):
    """Find the earliest word, then probe the moving register every 3742 ticks."""
    if count < 0:
        raise ValueError("nonnegative entry count required")
    x = install(a, b, stored, mask, entries)
    through = 500+9966*(10+148*max(0, len(stored)-1))
    events = []
    for word in MARKS:
        engine, t = first(x, word, through, backend, site=-175)
        if t is not None:
            events.append((t, word))
    if not events:
        return Report(engine, through, None, None, ())
    tick, word = min(events)
    readings = ()
    if count:
        windows = [(tick+3742*i, -175-1241*i, 1) for i in range(2*count)]
        _, bits = sample(x, windows, backend, flip=(tick, -175) if flip else None)
        readings = tuple(bits[i]+bits[i+1] for i in range(0, len(bits), 2))
    return Report(engine, through, tick, word, readings)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("a")
    parser.add_argument("b")
    parser.add_argument("stored")
    parser.add_argument("mask")
    parser.add_argument("--entry", action="append", nargs=2, metavar=("ADDRESS", "BIT_OP"),
                        default=[], help="e.g. --entry 157 1N")
    parser.add_argument("--count", type=int, default=1)
    parser.add_argument("--flip", action="store_true")
    args = parser.parse_args()
    memory = {int(i): v for i, v in args.entry}
    print(replay(args.a, args.b, args.stored, args.mask, memory, count=args.count, flip=args.flip))
