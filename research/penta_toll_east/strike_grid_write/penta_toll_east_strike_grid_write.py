"""Raw two-cell overwrite after a variable number of FIFO removals."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.penta_toll_east.strike_grid_append.penta_toll_east_strike_grid_append import (
    PLATE_START, PLATE_WIDTH, launch_phase, packet, plate, pop, program,
)
from research.penta_toll_east.strike_grid_fifo.penta_toll_east_strike_grid_fifo import (
    DRAIN_EARLY, DRAIN_PHASES, PACKETS, PERIOD, PHASE, REFERENCE_LATE, UNIT, WORDS,
    _execute, _frame, bits, prefix_stock,
)
from research.general.rule30.rule30 import Row


# A command encodes (regenerate on zero, write on raw low, write on raw high).
TAILS = {
    key: REFERENCE_LATE[:-8]+tuple((op, 0) for op in ops)
    for key, ops in {
        "000": (0, 6, 0, 3, 7, 6, 2, 1),
        "001": (0, 1, 3, 0, 7, 2, 1, 1),
        "010": (0, 0, 7, 1, 4, 7, 4, 3),
        "011": (0, 6, 0, 3, 7, 5, 6, 6),
        "100": (1, 6, 0, 6, 7, 1, 6, 2),
        "101": (0, 1, 5, 4, 1, 7, 5, 4),
        "110": (0, 0, 5, 7, 6, 1, 4, 0),
        "111": (1, 6, 0, 6, 7, 5, 5, 5),
    }.items()
}


def action(command, queue, pickup):
    if command not in TAILS or queue not in WORDS or pickup not in (0, 1):
        raise ValueError("expected a write command, a queue state and a raw bit")
    if queue == "11":
        return command[1+pickup]
    return "11" if queue == "1" or queue == "0" and command[0] == "1" else ""


def script(payload, i):
    if i < 0 or set(payload)-{"0", "1"}:
        raise ValueError("expected binary payload and nonnegative command index")
    return "1"+payload[i//2]*2 if i < 2*len(payload) else "101"


def flight(label, command):
    first = DRAIN_PHASES[label]
    second = (_execute(DRAIN_EARLY, first)+7) % 9
    return first, second, _execute(TAILS[command], second)


@lru_cache(maxsize=8)
def stock(command, backend="auto"):
    return _frame("", backend, True, TAILS[command], "high", (3, 1, 2, 0))


@dataclass(frozen=True)
class Slot:
    command: str
    before: str
    raw: int
    label: int
    pulse: bool
    after: str


def replay(word, count=None, backend="auto", *, payload="", consume=False, data=""):
    """Compare live packet windows, reporting plate, pin and next packet on every slot."""
    code = program(word)
    if count is None:
        count = len(code)+2*len(payload)+3
    if count < 1 or set(payload+data)-{"0", "1"} or (consume and payload):
        raise ValueError("expected a positive count, binary data and one policy")
    queue, saved = word, False
    initial = packet(queue, saved, bool(code))
    bound = count*UNIT+8
    east = (bits(PACKETS[initial], 8)+data).ljust(bound, "0")[:bound]
    slots = []
    for k in range(count):
        reading = k < len(code)
        if reading:
            command = code[k]
            west = prefix_stock(command, backend)
        else:
            command = "001" if consume else script(payload, k-len(code))
            west = stock(command, backend)
        if east[7] != (queue or "0")[0]:
            raise AssertionError(("head", k, queue, east[:8]))
        if not reading and (east[5] == "1") != bool(queue):
            raise AssertionError(("presence", k, queue, east[:8]))
        row = Row(west+east, -len(west))
        windows = ((69108, 168, 1), (PERIOD, PLATE_START, PLATE_WIDTH),
                   (PERIOD+19, -8, 1), (UNIT, 0, len(east)-UNIT))
        engine, values = sample(row, windows, backend)
        pickup, face, pin, east = values
        raw = int(pickup)
        if reading:
            saved, new = pop(saved, queue)
            label = 3+int(saved)
            first, second, landing = launch_phase(label, command, True)
        else:
            new = action(command, queue, raw)
            label = {"": 1, "0": 4, "1": 3, "11": 2*raw}[queue]
            first, second, landing = flight(label, command)
        if face[-8:] != bits(PACKETS[label], 8):
            raise AssertionError(("launch", k, label, face[-8:]))
        pulse = not queue
        if not (pulse == (face == plate(backend)) == (pin == "1") == (first == 0) == (second == 0)):
            raise AssertionError(("report", k, queue, first, second))
        target = packet(new, saved, k+1 < len(code))
        if landing != PHASE[target] or east[:8] != bits(PACKETS[target], 8):
            raise AssertionError(("return", k, target, landing, east[:8]))
        slots.append(Slot(command, queue, raw, label, pulse, new))
        queue = new
    return engine, tuple(slots)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--payload", default="", help="write these bits before live pickup")
    group.add_argument("--consume", action="store_true", help="stop after a live zero drains")
    parser.add_argument("--count", type=int)
    parser.add_argument("--data", default="", help="finite eastern patch")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, entries = replay(args.word, args.count, args.backend, payload=args.payload,
                           consume=args.consume, data=args.data)
    print(name)
    for index, slot in enumerate(entries):
        print(index, slot)
