"""A live bit chooses one of two pickup opportunities. Store and reduce both answers."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.penta_toll_east.strike_grid_append.penta_toll_east_strike_grid_append import (
    PLATE_START, PLATE_WIDTH, launch_phase, packet, plate, pop, program,
)
from research.penta_toll_east.strike_grid_block.penta_toll_east_strike_grid_block import TAILS, flight, occupied_packet, stock
from research.penta_toll_east.strike_grid_fifo.penta_toll_east_strike_grid_fifo import (
    DRAIN_EARLY, DRAIN_PHASES, PACKETS, PERIOD, PHASE, REFERENCE_LATE, UNIT,
    _execute, _frame, bits, prefix_stock,
)
from research.penta_toll_east.strike_grid_write.penta_toll_east_strike_grid_write import TAILS as WRITE_TAILS
from research.penta_toll.station.penta_toll_station import ADDR
from research.general.rule30.rule30 import Row


LATE = REFERENCE_LATE[:-8]+tuple((op, 0) for op in (0, 0, 2, 4, 4, 1, 3, 5))


def accept(mask, a, b):
    return (mask >> (2*a+b)) & 1


def card(mask):
    """Merge one equal-output pair among input words 00, 01 and 10."""
    if mask not in range(16):
        raise ValueError("expected a four-bit truth table")
    if accept(mask, 0, 0) == accept(mask, 1, 0):
        mode = "report"
    elif accept(mask, 0, 0) == accept(mask, 0, 1):
        mode = "low"
    else:
        mode = "high"
    labels = [3]
    for i in range(1, 5):
        w = bits(PACKETS[i], 8)
        labels.append(accept(mask, int(w[7]), int(w[3])))
    return mode, tuple(labels[i] for i in ADDR[mode])


def plan(code, mask):
    if code == "A":
        return WRITE_TAILS["001"], "high", (3, 2, 0, 0)
    if code == "L":
        return LATE, "high", (3, 0, 2, 1)
    if code == "G":
        return TAILS["E01"], *card(mask)
    raise ValueError("expected A, L or G")


@lru_cache(maxsize=18)
def special(code, mask, backend="auto"):
    return _frame("", backend, True, *plan(code, mask))


def landing(label, code, mask):
    first = DRAIN_PHASES[label]
    second = (_execute(DRAIN_EARLY, first)+7) % 9
    return first, second, _execute(plan(code, mask)[0], second)


@dataclass(frozen=True)
class Slot:
    command: str
    raw: int
    packet: int
    label: int
    first: int | None
    second: int | None
    pulse: bool
    after: int


def replay(word, block="", count=None, backend="auto", *, gate="01", mask=10, data=""):
    """Run raw cones. The 8 packet bits and the complete plate are checked each slot."""
    code = program(word)
    span = len(block)+5
    if count is None:
        count = len(code)+span+1
    if count < 1 or set(block+data+gate)-{"0", "1"} or len(gate) != 2 or mask not in range(16):
        raise ValueError("expected binary words, a gate, a mask and a positive count")
    queue, saved = word, False
    initial = packet(queue, saved, bool(code))
    bound = count*UNIT+8
    east = (bits(PACKETS[initial], 8)+data).ljust(bound, "0")[:bound]
    live = False
    a = b = None
    slots = []
    for k in range(count):
        phase = (k-len(code)) % span
        if k < len(code):
            command = code[k]
            west = prefix_stock(command, backend)
        elif phase <= len(block):
            head = "W" if phase == 0 else block[phase-1]
            key = (block+"E")[phase]+gate
            command = head+key
            west = stock(head, key, backend)
            if phase and live and (east[7] != head or int(east[3]) != a):
                raise AssertionError(("first answer", k, east[:8], a))
        else:
            command = "ALGR"[phase-len(block)-1]
            west = prefix_stock("R", backend) if command == "R" else special(command, mask, backend)
        pulse = False if k < len(code) else not live
        before = initial
        row = Row(west+east, -len(west))
        windows = ((69108, 168, 1), (PERIOD, PLATE_START, PLATE_WIDTH),
                   (PERIOD+19, -8, 1), (UNIT, 0, len(east)-UNIT))
        engine, values = sample(row, windows, backend)
        raw = int(values[0])
        if k < len(code):
            saved, queue = pop(saved, queue)
            label = 3+int(saved)
            first, second, last = launch_phase(label, command, True)
            initial = packet(queue, saved, k+1 < len(code))
            live = saved
        elif phase <= len(block):
            if phase == 0:
                a = int(gate[raw]) if live else None
                b = None
                label = 2*raw if live else 1
            else:
                label = 3+a if live else 1
            first, second, last = flight(label, key)
            initial = occupied_packet(key[0], a)
        elif command == "A":
            if a == 0:
                b = raw
            label = 1 if not live else 3 if a else 2*raw
            initial = 0 if not live else 1 if a else 3+b
            first, second, last = landing(label, command, mask)
        elif command == "L":
            if a == 1:
                b = raw
            label = 1 if not live else 2*raw if a else 3+b
            initial = occupied_packet(str(a), b)
            first, second, last = landing(label, command, mask)
        elif command == "G":
            if (east[7] == "1" or east[2] == "0") != live:
                raise AssertionError(("presence", k, east[:8]))
            if live and (int(east[7]), int(east[3])) != (a, b):
                raise AssertionError(("both answers", k, east[:8], a, b))
            label = 3+accept(mask, a, b) if live else 1
            initial = label if live else 0
            first, second, last = landing(label, command, mask)
        else:
            if live and int(east[7]) != accept(mask, a, b):
                raise AssertionError(("gate result", k, east[:8], a, b))
            label = 1 if not live else 2*raw if east[7] == "1" else 4
            live = live and east[7] == "1"
            initial = int(live)
            first, second, last = launch_phase(label, command, True)
        _, face, pin, east = values
        if face[-8:] != bits(PACKETS[label], 8):
            raise AssertionError(("launch", k, command, label, face[-8:]))
        if not (pulse == (face == plate(backend)) == (pin == "1") == (first == 0) == (second == 0)):
            raise AssertionError(("report", k, command, first, second))
        if last != PHASE[initial] or east[:8] != bits(PACKETS[initial], 8):
            raise AssertionError(("return", k, command, initial, last, east[:8]))
        slots.append(Slot(command, raw, before, label, a, b, pulse, initial))
    return engine, tuple(slots)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--block", default="")
    parser.add_argument("--gate", default="01", choices=("00", "01", "10", "11"))
    parser.add_argument("--mask", type=int, default=10, choices=range(16))
    parser.add_argument("--count", type=int)
    parser.add_argument("--data", default="", help="finite eastern patch")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, entries = replay(args.word, args.block, args.count, args.backend, gate=args.gate,
                           mask=args.mask, data=args.data)
    print(name)
    for index, slot in enumerate(entries):
        print(index, slot)
