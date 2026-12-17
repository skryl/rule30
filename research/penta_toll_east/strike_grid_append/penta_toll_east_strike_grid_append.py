"""Read an arbitrary FIFO word and verify the handoff to its generated pair."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import VERTICAL
from research.general.orbits.orbits import sample
from research.penta_toll_east.strike_grid.penta_toll_east_strike_grid import SPIN, _cards, _custom, _primary
from research.penta_toll_east.strike_grid_fifo.penta_toll_east_strike_grid_fifo import (
    CLOSED_PACKET, DRAIN_EARLY, DRAIN_PHASES, GAP, MARK, PACKETS, PERIOD, PHASE,
    PREFIX_TAILS, REFERENCE_LATE, SENSOR, SPAN, UNIT, WORDS, _execute, _frame, bits,
    prefix_stock, probe_starts,
)
from research.general.rule30.rule30 import Row


PLATE_START = -118687
PLATE_WIDTH = 118695


@lru_cache(maxsize=2)
def plate(backend="auto"):
    """The single fixed spatial word of Fifo.Plate.alarm."""
    marker = _custom((SPIN,)*7, (SPIN,)*34, 1247, "", backend)
    strip = _primary((27566, 286418), _cards(DRAIN_EARLY, marker, backend), backend)
    if len(strip) != 128126:
        raise AssertionError("wrong common western strip length")
    return strip[PLATE_START:]+bits(PACKETS[1], 8)


def pop(seen, queue):
    """Autonomous one-bit control, independent of the input and the slot index."""
    if not queue:
        return seen, ""
    high = queue[0] == "1"
    append = high and (not seen or len(queue) == 1)
    return seen or high, queue[1:]+("11" if append else "")


def program(word, *, append=True):
    """The first head belongs to the packet. Western commands contain its tail."""
    if set(word)-{"0", "1"} or (not append and not word):
        raise ValueError("expected binary input, nonempty for Stem")
    body = word if append else word[:-1]
    return body[1:]+("E" if body else "")


def tick(k, tape):
    """An exact step of the cyclic tag program with appendants 11 and empty."""
    if not tape:
        return ""
    return tape[1:]+("11" if k % 2 == 0 and tape[0] == "1" else "")


@lru_cache(maxsize=32)
def cyclic_stock(code, phase, backend="auto", positive=False):
    """Use Stem's non-producing card on odd slots and Append's handoff at either phase."""
    cmd = code[0]
    if cmd == "R" or (phase == 0 and len(code) == 1 and not positive):
        return prefix_stock(code, backend)
    future = cyclic_stock(code[1:], 1-phase, backend, positive) if len(code) > 1 else ""
    dest = (1, 0, 0, 0) if positive and not phase else (1, 0, 1, 1-phase)
    return _frame(future, backend, True, PREFIX_TAILS["A" if cmd == "E" else cmd], "high", dest)


def packet(queue, saved, preliminary):
    if preliminary:
        return int(queue[0])+(0 if saved else 3)
    return CLOSED_PACKET[WORDS.index(queue)]


def launch_phase(label, command, append):
    first = DRAIN_PHASES[label]
    second = (_execute(DRAIN_EARLY, first)+7) % 9
    if command == "R":
        tail = REFERENCE_LATE
    else:
        tail = PREFIX_TAILS["A" if append and command == "E" else command]
    return first, second, _execute(tail, second)


def leap(t):
    """One sample at a time. Requires a blank exterior east of the initial packet."""
    return -8 if t % UNIT == PERIOD+19 else t+8


@dataclass(frozen=True)
class Slot:
    command: str
    queue: str
    saved: bool
    label: int
    pulse: bool
    after: str


@dataclass(frozen=True)
class CyclicSlot(Slot):
    tape: str
    next_tape: str


def replay(word, count=None, backend="auto", *, data="", append=True, scan=False, moving=False,
           cyclic=False, positive=False):
    """Use exact slot cuts, checking registers, launches, and both observation sites."""
    if (cyclic or positive) and not append or cyclic and positive:
        raise ValueError("choose one of Cyclic, Positive or Stem")
    code = program(word, append=append)
    if count is None:
        count = len(code)+2
    if count < 1 or set(data)-{"0", "1"}:
        raise ValueError("expected a positive slot count and a binary east")
    if moving and data.strip("0"):
        raise ValueError("the one-tap path requires a blank east")
    commands = code+"R"*(count+2)
    saved = positive if append else word[-1] == "1"
    tape = word
    queue = "11" if positive and not word else word
    bound = count*UNIT+(SPAN-1 if scan else 8)
    if moving:
        bound = 2*count*UNIT+8
    initial = packet(queue, saved, bool(code))
    east = (bits(PACKETS[initial], 8)+data).ljust(bound, "0")[:bound]
    slots, blocks = [], []
    for k, command in enumerate(commands[:count]):
        i = packet(queue, saved, command != "R")
        if east[:8] != bits(PACKETS[i], 8) or east[7] != (queue or "0")[0]:
            raise AssertionError(("head", k, queue, i, east[:8]))
        cut = commands[k:k+1+int(scan)]
        stock = (cyclic_stock(cut, k % 2, backend, positive) if cyclic or positive else
                 prefix_stock(cut, backend, append=append))
        windows = [
            (69108, 168, 1, "raw"), (PERIOD, PLATE_START, PLATE_WIDTH, "plate"),
            (PERIOD+19, -8, 1, "pin"), (UNIT, 0, len(east)-UNIT, "next"),
        ]
        if scan:
            windows.extend((t, SENSOR, 1, "trace") for t in range(UNIT))
        else:
            windows.extend((PERIOD+MARK+gap+t, SENSOR, 1, "trace")
                           for gap in (0, GAP) for t in range(len(VERTICAL)))
        if moving:
            windows.extend((t, leap(k*UNIT+t), 1, "moving") for t in range(UNIT))
        windows.sort()
        row = Row(stock+east, -len(stock))
        name, values = sample(row, (w[:3] for w in windows), backend)
        fixed = {w[3]: v for w, v in zip(windows, values) if w[3] not in ("trace", "moving")}
        trace = "".join(v for w, v in zip(windows, values) if w[3] == "trace")
        if scan:
            blocks.append(trace)
            trace = "".join(trace[d:d+len(VERTICAL)]
                            for d in (PERIOD+MARK, PERIOD+MARK+GAP))
        pulse = not queue
        if moving:
            highs = [w[0] for w, v in zip(windows, values) if w[3] == "moving" and v == "1"]
            if highs != ([PERIOD+19] if pulse else []):
                raise AssertionError(("moving path", k, highs))
        if (cyclic or positive) and command != "R":
            active = k % 2 == 0 and queue[0] == "1"
            future = saved and not active if positive else saved or active
            new = word[k+1:]+("11" if future else "")
        elif append:
            future, new = pop(saved, queue)
        else:
            future = saved
            new = queue[1:]+("11" if queue == "1" else "")
        if command == "R":
            label = {"": 1, "0": 4, "1": 2*int(fixed["raw"]), "11": 3}[queue]
        else:
            label = 3+int(future)
        if (fixed["plate"] == plate(backend)) != pulse:
            raise AssertionError(("spatial plate", k))
        raw = fixed["plate"][-8:]
        if raw != bits(PACKETS[label], 8):
            raise AssertionError(("intermediate packet", k, label, raw))
        vacant = east[2] == "1" and east[7] == "0" and raw[3] == "1"
        if append and (east[7] if raw[3] == "1" else east[2]) != str(int(saved)):
            raise AssertionError(("flag", k, saved))
        first, second, landing = launch_phase(label, command, append)
        if not (vacant == pulse == (fixed["pin"] == "1") == (first == 0)
                == (second == 0) == (trace == VERTICAL*2)):
            raise AssertionError(("report", k, queue, vacant, first, second))
        target = packet(new, future, commands[k+1] != "R")
        east = fixed["next"]
        if landing != PHASE[target] or east[:8] != bits(PACKETS[target], 8):
            raise AssertionError(("returned packet", k, target, landing, east[:8]))
        if cyclic or positive:
            logical = tick(k, tape)
            if positive:
                if (k < len(code) and queue[:1] != tape[:1]) or (k >= len(code) and pulse != bool(tape)):
                    raise AssertionError(("positive alarm", k, queue, tape, pulse))
            elif (queue[:1], new[:1]) != (tape[:1], logical[:1]):
                raise AssertionError(("cyclic head or vacancy", k, queue, tape, new, logical))
            slots.append(CyclicSlot(command, queue, saved, label, pulse, new, tape, logical))
            tape = logical
        else:
            slots.append(Slot(command, queue, saved, label, pulse, new))
        queue, saved = new, future
    if scan:
        stock = (cyclic_stock(commands[count], count % 2, backend, positive) if cyclic or positive
                 else prefix_stock(commands[count], backend, append=append))
        _, tail = sample(Row(stock+east, -len(stock)), ((t, SENSOR, 1) for t in range(SPAN-1)),
                         backend)
        blocks.append("".join(tail))
        found = list(probe_starts("".join(blocks)))
        expected = [k*UNIT+PERIOD+MARK for k, slot in enumerate(slots) if slot.pulse]
        if found != expected:
            raise AssertionError(("stationary path", found, expected))
    return name, tuple(slots)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--count", type=int)
    parser.add_argument("--data", default="", help="finite eastern patch")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--stem", action="store_true", help="start the singleton rule after the stem")
    group.add_argument("--cyclic", action="store_true", help="compare the full cyclic tape to its occupancy")
    group.add_argument("--positive", action="store_true", help="report any active high after handoff")
    parser.add_argument("--scan", action="store_true", help="check all 18-tap start times")
    parser.add_argument("--leap", action="store_true", help="check every tick of the one-tap path")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, entries = replay(args.word, args.count, args.backend, data=args.data,
                             append=not args.stem, scan=args.scan, moving=args.leap,
                             cyclic=args.cyclic, positive=args.positive)
    print(engine)
    for index, entry in enumerate(entries):
        print(index, entry)
