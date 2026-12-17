"""Recurrent two-input logic. Each table entry stores low, stores high or stops."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.penta_toll_east.strike_grid_append.penta_toll_east_strike_grid_append import PLATE_START, PLATE_WIDTH, plate
from research.penta_toll_east.strike_grid_block.penta_toll_east_strike_grid_block import occupied_packet
from research.penta_toll_east.strike_grid_dual.penta_toll_east_strike_grid_dual import landing, special
from research.penta_toll_east.strike_grid_fifo.penta_toll_east_strike_grid_fifo import (
    CLOCK, DRAIN_EARLY, DRAIN_PHASES, PACKETS, PERIOD, PHASE, REFERENCE_LATE, UNIT,
    _execute, _primary, _remainder, bits, load, opening, put,
)
from research.penta_toll.station.penta_toll_station import header, image, mapped
from research.general.rule30.rule30 import Row


TAIL = REFERENCE_LATE[:-8]+tuple((op, 0) for op in (3, 5, 6, 2, 4, 7, 6, 1))
HEADER = (image("high", 0), image("high", 2), image("report", 1),
          image("high", 1), image("high", 3))


def table(rule):
    if len(rule) != 4 or set(rule)-{"0", "1", "-"}:
        raise ValueError("expected four outcomes for 00, 01, 10, 11")
    labels = [3]
    for i in range(1, 5):
        w = bits(PACKETS[i], 8)
        labels.append("01-".index(rule[2*int(w[7])+int(w[3])]))
    return tuple(labels[HEADER.index(i)] for i in range(5))


@lru_cache(maxsize=8)
def stock(rule, backend="auto"):
    """Directly program the full five-state map between the header and padding."""
    ops = header("high", 0)+mapped(table(rule))+76*mapped(range(5))
    body = _remainder("", backend, DRAIN_EARLY, TAIL)
    y = opening(_primary((27566, 286418), body, backend), False, backend)
    for _ in range(3):
        y = load((CLOCK,), y, backend)
        y = put(y, 136166, 18, backend)
    y = load(ops, y, backend)
    if len(y) != UNIT:
        raise AssertionError("wrong western prefix length")
    return y


def route(label):
    first = DRAIN_PHASES[label]
    second = (_execute(DRAIN_EARLY, first)+7) % 9
    return first, second, _execute(TAIL, second)


@dataclass(frozen=True)
class Slot:
    command: str
    raw: int
    state: str
    fresh: int | None
    label: int
    pulse: bool
    after: str


def replay(rules, count=None, backend="auto", *, initial="0", data=""):
    """The stored bit chooses the next pickup opportunity. A stopped state is absorbing."""
    if not rules or initial not in ("0", "1", "-") or set(data)-{"0", "1"}:
        raise ValueError("expected a nonempty program, a valid initial state and binary data")
    for rule in rules:
        table(rule)
    if count is None:
        count = 3*len(rules)+1
    if count < 1:
        raise ValueError("expected a positive count")
    q, fresh = initial, None
    bound = count*UNIT+8
    first_packet = 0 if q == "-" else 3+int(q)
    east = (bits(PACKETS[first_packet], 8)+data).ljust(bound, "0")[:bound]
    slots = []
    for k in range(count):
        stage = k % 3
        command = "AL"[stage] if stage < 2 else rules[k//3 % len(rules)]
        west = special(command, 10, backend) if stage < 2 else stock(command, backend)
        row = Row(west+east, -len(west))
        windows = ((69108, 168, 1), (PERIOD, PLATE_START, PLATE_WIDTH),
                   (PERIOD+19, -8, 1), (UNIT, 0, len(east)-UNIT))
        engine, values = sample(row, windows, backend)
        raw = int(values[0])
        pulse = q == "-"
        new = q
        if stage == 0:
            if (east[5], east[7]) != ("0" if pulse else "1", "0" if pulse else q):
                raise AssertionError(("state", k, q, east[:8]))
            fresh = raw if q == "0" else None
            label = 1 if pulse else 3 if q == "1" else 2*raw
            target = 0 if pulse else 1 if q == "1" else 3+raw
            p, s, last = landing(label, command, 10)
        elif stage == 1:
            if q == "1":
                fresh = raw
            label = 1 if pulse else 2*raw if q == "1" else 3+fresh
            target = occupied_packet(q, fresh)
            p, s, last = landing(label, command, 10)
        else:
            if not pulse:
                if (east[7], int(east[3])) != (q, fresh):
                    raise AssertionError(("pair", k, q, fresh, east[:8]))
                new = command[2*int(q)+fresh]
            label = 1 if pulse else 2*raw if new == "-" else 3+int(new)
            target = 0 if new == "-" else 3+int(new)
            p, s, last = route(label)
        _, face, pin, east = values
        if face[-8:] != bits(PACKETS[label], 8):
            raise AssertionError(("launch", k, command, label, face[-8:]))
        if not (pulse == (face == plate(backend)) == (pin == "1") == (p == 0) == (s == 0)):
            raise AssertionError(("report", k, command, p, s))
        if last != PHASE[target] or east[:8] != bits(PACKETS[target], 8):
            raise AssertionError(("return", k, command, target, last, east[:8]))
        slots.append(Slot(command, raw, q, fresh, label, pulse, new))
        q = new
    return engine, tuple(slots)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("rules", nargs="+", help="four outputs 0/1/- for each rule")
    parser.add_argument("--initial", default="0", choices=("0", "1", "-"))
    parser.add_argument("--count", type=int)
    parser.add_argument("--data", default="", help="finite eastern patch")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, entries = replay(args.rules, args.count, args.backend, initial=args.initial, data=args.data)
    print(name)
    for index, slot in enumerate(entries):
        print(index, slot)
