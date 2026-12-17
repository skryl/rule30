"""A generated pair writes a prescribed word followed by one live or programmed bit."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.penta_toll_east.strike_grid_append.penta_toll_east_strike_grid_append import (
    PLATE_START, PLATE_WIDTH, launch_phase, packet, plate, pop, program,
)
from research.penta_toll_east.strike_grid_fifo.penta_toll_east_strike_grid_fifo import (
    DRAIN_EARLY, DRAIN_PHASES, PACKETS, PERIOD, PHASE, REFERENCE_LATE, UNIT,
    _execute, _frame, bits, prefix_stock,
)
from research.general.rule30.rule30 import Row


# The key consists of next head (E means trailing singleton) and the two gate bits.
TAILS = {
    key: REFERENCE_LATE[:-8]+tuple((op, 0) for op in ops)
    for key, ops in {
        "E00": (2, 6, 1, 4, 5, 6, 2, 5), "E01": (0, 3, 5, 5, 7, 6, 2, 1),
        "E10": (1, 4, 6, 4, 6, 2, 3, 7), "E11": (0, 2, 4, 6, 1, 7, 1, 3),
        "000": (2, 6, 1, 5, 6, 2, 1, 4), "001": (0, 0, 5, 0, 0, 7, 5, 7),
        "010": (0, 3, 0, 2, 7, 6, 2, 7), "011": (0, 0, 4, 7, 0, 7, 5, 0),
        "100": (0, 5, 1, 7, 1, 7, 1, 3), "101": (0, 3, 5, 5, 7, 6, 7, 0),
        "110": (0, 1, 7, 7, 6, 2, 7, 5), "111": (0, 2, 1, 7, 5, 3, 7, 5),
    }.items()
}


def occupied_packet(head, tail):
    if tail is None:
        return 0
    return {"0": (3, 2), "1": (4, 1), "E": (3, 4)}[head][int(tail)]


def flight(label, key):
    first = DRAIN_PHASES[label]
    second = (_execute(DRAIN_EARLY, first)+7) % 9
    return first, second, _execute(TAILS[key], second)


@lru_cache(maxsize=36)
def stock(head, key, backend="auto"):
    """W is the initial two-cell write. Later transfers carry one stored bit."""
    if head not in "W01" or len(head) != 1 or key not in TAILS:
        raise ValueError("invalid block instruction")
    mode = "report" if head == "0" else "high"
    dest = (3, 1, 2, 0) if head == "W" else (3, 1, 1, 0)
    return _frame("", backend, True, TAILS[key], mode, dest)


@dataclass(frozen=True)
class Slot:
    command: str
    before: str
    raw: int
    tail: str | None
    label: int
    pulse: bool
    after: str


def replay(word, block, count=None, backend="auto", *, gate="01", data=""):
    """Check each raw slot against a list with the entire block inserted at once."""
    code = program(word)
    span = len(block)+2
    if count is None:
        count = len(code)+span+1
    if count < 1 or set(block+data+gate)-{"0", "1"} or len(gate) != 2:
        raise ValueError("expected binary words, a two-bit gate and a positive count")
    queue, saved, tail = word, False, None
    initial = packet(queue, saved, bool(code))
    bound = count*UNIT+8
    east = (bits(PACKETS[initial], 8)+data).ljust(bound, "0")[:bound]
    slots = []
    for k in range(count):
        phase = (k-len(code)) % span
        if k < len(code):
            command = code[k]
            west = prefix_stock(command, backend)
        elif phase == span-1:
            command = "R"
            west = prefix_stock(command, backend)
        else:
            head = "W" if phase == 0 else block[phase-1]
            key = (block+"E")[phase]+gate
            command = head+key
            west = stock(head, key, backend)
            if phase:
                if (east[7] == "1" or east[2] == "0") != bool(queue):
                    raise AssertionError(("occupancy", k, queue, east[:8]))
                if queue and (east[3] != tail or queue != block[phase-1:]+tail):
                    raise AssertionError(("held bit", k, queue, tail, east[:8]))
        if east[7] != (queue or "0")[0]:
            raise AssertionError(("head", k, queue, east[:8]))
        row = Row(west+east, -len(west))
        windows = ((69108, 168, 1), (PERIOD, PLATE_START, PLATE_WIDTH),
                   (PERIOD+19, -8, 1), (UNIT, 0, len(east)-UNIT))
        engine, values = sample(row, windows, backend)
        pickup, face, pin, east = values
        raw = int(pickup)
        if k < len(code):
            saved, new = pop(saved, queue)
            label = 3+int(saved)
            first, second, landing = launch_phase(label, command, True)
            target = packet(new, saved, k+1 < len(code))
        elif phase == span-1:
            if queue != (tail or ""):
                raise AssertionError(("singleton", k, queue, tail))
            label = {"": 1, "0": 4, "1": 2*raw}[queue]
            new = "11" if queue == "1" else ""
            first, second, landing = launch_phase(label, command, True)
            target = packet(new, False, False)
        else:
            if phase == 0:
                if queue not in ("", "11"):
                    raise AssertionError(("write", k, queue))
                tail = gate[raw] if queue else None
                label = 2*raw if queue else 1
                new = block+tail if queue else ""
            else:
                label = 3+int(tail) if queue else 1
                new = queue[1:]
            first, second, landing = flight(label, key)
            target = occupied_packet(key[0], tail)
        if face[-8:] != bits(PACKETS[label], 8):
            raise AssertionError(("launch", k, label, face[-8:]))
        pulse = not queue
        if not (pulse == (face == plate(backend)) == (pin == "1") == (first == 0) == (second == 0)):
            raise AssertionError(("report", k, queue, first, second))
        if landing != PHASE[target] or east[:8] != bits(PACKETS[target], 8):
            raise AssertionError(("return", k, target, landing, east[:8]))
        slots.append(Slot(command, queue, raw, tail, label, pulse, new))
        queue = new
    return engine, tuple(slots)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("block")
    parser.add_argument("--gate", default="01", choices=("00", "01", "10", "11"))
    parser.add_argument("--count", type=int)
    parser.add_argument("--data", default="", help="finite eastern patch")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, entries = replay(args.word, args.block, args.count, args.backend, gate=args.gate,
                           data=args.data)
    print(name)
    for index, slot in enumerate(entries):
        print(index, slot)
