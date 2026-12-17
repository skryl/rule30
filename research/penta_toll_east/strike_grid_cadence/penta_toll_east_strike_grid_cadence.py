"""Cadence first-contact receiver and four-phase moving-tap calibration."""

from argparse import ArgumentParser
from functools import lru_cache

from research.general.orbits.orbits import EXE, sample
from research.penta_toll_east.strike_grid_append.penta_toll_east_strike_grid_append import PLATE_START, PLATE_WIDTH, plate
from research.penta_toll_east.strike_grid_fifo.penta_toll_east_strike_grid_fifo import (
    BELL_PACKET, DRAIN_EARLY, DRAIN_LATE, DRAIN_PHASES, PACKETS, PERIOD, PHASE,
    UNIT, WORDS, Slot, _execute, _frame, bits, step,
)
from research.general.rule30.rule30 import Row

GATES = ("00",)*5 + ("01", "00")
OPS = {
    "00": (0, 0, 2, 6, 1, 0, 0, 1),
    "01": (0, 1, 4, 2, 3, 6, 0, 1),
    "10": (0, 1, 5, 6, 1, 5, 4, 1),
    "11": (1, 4, 7, 2, 4, 2, 6, 3),
}


def fixed_prefix(padding):
    """Four highs reproduce Fixed through slot 23. Padding 10 is a negative control."""
    if padding not in (2, 6, 10):
        raise ValueError("padding must be 2, 6 or 10")
    return "10"+"0"*padding+"1"+"0"*672987+"1"+"0"*8388607+"1"


def tail(gate):
    if gate not in OPS:
        raise ValueError("expected two binary gate bits")
    return DRAIN_LATE[:-8] + tuple((op, 0) for op in OPS[gate])


def flight(gate, label):
    """The two launch phases and the final stored packet's phase."""
    first = DRAIN_PHASES[label]
    middle = (_execute(DRAIN_EARLY, first)+7) % 9
    return first, middle, _execute(tail(gate), middle)


def advance(q, gate, raw):
    if gate not in OPS or raw not in (0, 1):
        raise ValueError("expected a unary gate and one raw bit")
    return "0" if q == "" else step(q, int(gate[raw]))


def contact(q, gate, raw):
    new = advance(q, gate, raw)
    label = 2*raw if q == "1" else {"11": 3, "0": 4, "": 1}[q]
    return Slot(q, raw, label, q == "", new)


def schedule(readings, gates=GATES):
    """Finite receiver model for a caller-supplied sequence of raw bits."""
    if not gates:
        raise ValueError("need at least one gate")
    q = "11"
    for k, raw in enumerate(readings):
        slot = contact(q, gates[k % len(gates)], raw)
        yield slot
        q = slot.after


def rotation(a, b):
    """Delay, in half-toggle periods, to rotate a,b,!a,!b to 1100."""
    return 4+{(1, 1): 0, (0, 1): 1, (0, 0): 2, (1, 0): 3}[a, b]


@lru_cache(maxsize=4)
def stock(gate, backend="auto"):
    return _frame("", backend, True, tail(gate), "report", (1, 2, 3, 0))


def replay(data="", count=6, gates=GATES, backend="auto"):
    """Replay the exact eastern cone with the returning western controller."""
    if set(data)-{"0", "1"} or count < 1 or not gates or any(g not in OPS for g in gates):
        raise ValueError("need binary input, positive count and a nonempty gate program")
    bound = count*UNIT+8
    east = (bits(PACKETS[3], 8)+data).ljust(bound, "0")[:bound]
    q = "11"
    result = []
    for k in range(count):
        gate = gates[k % len(gates)]
        row = Row(stock(gate, backend)+east, -UNIT)
        windows = ((69108, 168, 1), (PERIOD, PLATE_START, PLATE_WIDTH),
                   (PERIOD+19, -8, 1), (UNIT, 0, len(east)-UNIT))
        _, (raw, face, pin, east) = sample(row, windows, backend)
        slot = contact(q, gate, int(raw))
        q = slot.after
        a, b, c = flight(gate, slot.label)
        if face[-8:] != bits(PACKETS[slot.label], 8):
            raise AssertionError(("launch", k, face[-8:], slot))
        if not (slot.pulse == (face == plate(backend)) == (pin == "1") == (a == 0) == (b == 0)):
            raise AssertionError(("report", k, pin, slot))
        target = BELL_PACKET[WORDS.index(slot.after)]
        if c != PHASE[target] or east[:8] != bits(PACKETS[target], 8):
            raise AssertionError(("return", k, c, target, east[:8], slot))
        result.append(slot)
    return tuple(result)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=6)
    parser.add_argument("--data", default="")
    parser.add_argument("--fixed-prefix", action="store_true",
                        help="Fixed startup through slot 5 or slot 19, using --count 6 or 20")
    parser.add_argument("--gates", nargs="+", choices=OPS, default=GATES)
    args = parser.parse_args()
    if not EXE.is_file():
        parser.error("build the orbit sampler first")
    if args.fixed_prefix:
        if args.data or args.count not in (6, 20) or tuple(args.gates) != GATES:
            parser.error("use --count 6 or 20, no data and the default gate program")
        cases = (2, 6, 10) if args.count == 6 else (2, 6)
        for padding in cases:
            trial = replay(fixed_prefix(padding), args.count)
            print(padding, "".join(str(s.pickup) for s in trial), trial[-1], flush=True)
    else:
        for index, entry in enumerate(replay(args.data, args.count, args.gates)):
            print(index, entry)
