"""The noncommuting cyclic program [1010,000] on a fixed-background Grid."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.penta_toll_east.strike_grid_append.penta_toll_east_strike_grid_append import PLATE_START, PLATE_WIDTH, plate
from research.penta_toll_east.strike_grid_fifo.penta_toll_east_strike_grid_fifo import (
    PACKETS, PERIOD, PREFIX_TAILS, UNIT, _frame, bits, prefix_stock,
)
from research.penta_toll_east.strike_grid_growth.penta_toll_east_strike_grid_growth import read_field
from research.general.rule30.rule30 import Row


U, V = "1010", "000"
TAIL = PREFIX_TAILS["A"][:-8]+tuple((op, 0) for op in (0, 0, 0, 0, 0, 1, 1, 1))
DEST = {"hold": (1, 0, 1, 0), "save": (1, 0, 1, 1), "clear": (0, 0, 0, 0)}


def out(parity, data):
    return "".join((V if (i+parity) % 2 else U) for i, b in enumerate(data) if b == "1")


@dataclass(frozen=True)
class Op:
    face: str
    mode: str
    optional: bool = False


def literal(word, mode="hold"):
    return tuple(Op(b, mode) for b in word)


def gated(word):
    return tuple(Op(b, "hold", True) for b in word)


RESET = (Op("-", "clear"),)


def script(word):
    """Expand the suffix by a bounded number of transductions."""
    if set(word) - {"0", "1"}:
        raise ValueError("expected a binary tape")
    if not word:
        return ()
    suffix = word[1:]
    a = len(word) % 2
    f = out(1, suffix)
    c = (a+len(f)) % 2
    g = out(a, f)
    front = literal(word[0], "save")+literal(suffix)+gated(U)+literal(f)
    middle = gated(out(a, U))+(RESET if a else ())
    last = (literal(g)+gated(out(1, out(a, U)))+literal(out(1, g))+RESET
            if c else literal(g, "save"))
    return front+middle+last


def command(op, following):
    if op is None:
        return "regular", "R"
    if following is None:
        next_face = "A"
    elif following.face in ("-", "0"):
        next_face = "0"
    else:
        next_face = "G" if following.optional else "1"
    return op.mode, next_face


@dataclass(frozen=True)
class Slot:
    instruction: tuple[str, str]
    head: str
    saved: bool
    packet: int
    visible: bool
    report: bool


def slots(word):
    ops = script(word)
    q = False
    size = len(ops)
    for j in range(7*(1+size//7)):
        if j < size:
            op = ops[j]
            next_op = ops[j+1] if j+1 < size else None
            visible = op.face != "-" and (not op.optional or q)
            head = op.face if visible else "0"
            yield Slot(command(op, next_op), head, q, int(head)+(0 if q else 3), visible, False)
            if op.mode == "save":
                q = q or head == "1"
            elif op.mode == "clear":
                q = False
        else:
            packet = 0 if not q else (1 if (j-size) % 2 == 0 else 4)
            yield Slot(command(None, None), str(int(q)), q, packet, q and j == size, not q)


def check(word, steps=30):
    """Compare every transmitted symbol to an independent, literal FIFO."""
    if steps < 0:
        raise ValueError("expected nonnegative extra commands")
    tape, k = word, 0
    display, reports = [], []

    def consume(tick, bit):
        nonlocal tape, k
        if not tape or tape[0] != bit:
            raise AssertionError((tick, bit, tape, k))
        display.append((tick, bit, len(tape)))
        tape = tape[1:]+((V if k % 2 else U) if bit == "1" else "")
        k += 1

    plan = tuple(slots(word))
    for j, z in enumerate(plan):
        if z.visible:
            consume(UNIT*j, z.head)
        if z.report:
            reports.append(UNIT*j+PERIOD)
            if tape:
                raise AssertionError(("premature report", tape))
    if bool(tape) == bool(reports):
        raise AssertionError(("wrong verdict", word))
    if tape:
        for i in range(1, steps+1):
            if not read_field(-1, 7*i):
                raise AssertionError(("guard", i))
            consume(UNIT*len(plan)+7*i, str(read_field(-16, 7*i)))
    return tuple(display), tuple(reports)


@lru_cache(maxsize=16)
def stock(instruction, backend):
    mode, c = instruction
    if c == "R":
        return prefix_stock("R", backend)
    back = TAIL if c == "G" else PREFIX_TAILS[c]
    return _frame("", backend, True, back, "high", DEST[mode])


def raw(word, count=2, backend="auto", data="1"):
    """Replay exact cones of the given number of slots, including gated writes."""
    plan = tuple(slots(word))
    if not 1 <= count <= len(plan) or set(data) - {"0", "1"}:
        raise ValueError("expected a positive count through the end of the Grid and binary east")
    east = (bits(PACKETS[plan[0].packet], 8)+data).ljust(UNIT*count+8, "0")[:UNIT*count+8]
    readings = []
    for j, state in enumerate(plan[:count]):
        west = stock(state.instruction, backend)
        if west[-1] != "0" or east[:8] != bits(PACKETS[state.packet], 8) or east[7] != state.head:
            raise AssertionError(("head", j, state, east[:8]))
        row = Row(west+east, -len(west))
        windows = ((PERIOD, PLATE_START, PLATE_WIDTH), (PERIOD+19, -8, 1), (UNIT, 0, len(east)-UNIT))
        engine, (face, pin, east) = sample(row, windows, backend)
        if not ((face == plate(backend)) == state.report == (pin == "1")):
            raise AssertionError(("report", j, state, pin))
        if j+1 < len(plan) and east[:8] != bits(PACKETS[plan[j+1].packet], 8):
            raise AssertionError(("landing", j, east[:8]))
        readings.append((j, state.instruction, state.head, state.report, int(east[:8][::-1], 2)))
    return engine, tuple(readings)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--steps", type=int, default=10)
    parser.add_argument("--raw", type=int, help="also replay this many Grid slots")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    trace, alarms = check(args.word, args.steps)
    for item in trace:
        print(item)
    print("plate", alarms)
    if args.raw:
        print(raw(args.word, args.raw, args.backend))
