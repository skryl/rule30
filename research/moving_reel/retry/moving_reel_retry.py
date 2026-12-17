"""A repeated payload, a generated busy cell and an autonomous second chance."""
from argparse import ArgumentParser
from dataclasses import dataclass, field
from functools import lru_cache

from research.cyclic.scan_shuttle.cyclic_scan_shuttle import FINAL, PAIRS, RISE, flight, instruction
from research.cyclic.scan_twin.cyclic_scan_twin import commands, control, table, validate
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.hidden_tile.holly_nine_countdown.hidden_tile_holly_nine_countdown import SPATIAL, starts
from research.moving_reel.overview.moving_reel import rule
from research.moving_reel.station.moving_reel_station import (CODE, FORWARD, PROMOTE, ROTATE, SENSOR,
                                 SETTLE, START, literal)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

SOURCE = (14, 22, 3298080)
READ = (10, 15, 32508)
SEND = (13, 19, 254439)
GATE = (4, 6, 10)
PERIOD = 13367
REPORT = 1144
MAPPING = "0213"
RAW = {"busy": "000", "ready": "011", "quiet": "111"}
RESULT = {"busy": "001", "ready": "000", "quiet": "011"}
NEXT = {"busy": "ready", "ready": "busy", "quiet": "quiet"}


def code(op):
    return word(op[2], op[1])


@lru_cache(maxsize=4)
def western(turns, backend):
    """No input data, phase choices or dates enter the controller."""
    tape = ""
    keys = instruction(tuple(CODE[z] for z in table(MAPPING)))
    for _ in range(turns):
        tape = control((SETTLE, SEND, GATE), tape, backend)
        tape = flight(120, tape, backend)
        tape = control((RISE, ROTATE, ROTATE), tape, backend)
        tape = preload(tape, 16, tuple(map(int, PAIRS)), backend)+word(FINAL, 22)
        tape = control((FORWARD, PROMOTE, *commands(keys)), tape, backend)
    tape = control((SOURCE, READ, SEND, GATE), tape, backend)
    validate(len(tape), 62+turns*PERIOD, "western length")
    return tape


@dataclass(frozen=True)
class Trace:
    backend: str
    answer: int
    states: tuple
    packets: tuple
    events: tuple
    column: str = field(repr=False)


def replay(bits, turns=4, *, east="", right="0", backend="auto", source=False,
           status=None, packet=None):
    """Use a single ordinary orbit unless a diagnostic edit is specified."""
    if len(binary(bits)) != 3 or turns < 1:
        raise ValueError("supply three source bits and a positive number of turns")
    if int(source)+(status is not None)+(packet is not None) > 1:
        raise ValueError("choose one diagnostic")
    v = rule(*map(int, bits))
    for k in (status, packet):
        if k is not None and (v or k not in range(turns)):
            raise ValueError("status and packet edits require an active visit")
    tape = western(turns+1, backend)
    row = Row(tape+literal(bits)+binary(east), 21-len(tape), right=right)
    flip = (14, 13) if source else None
    state = "quiet" if v ^ source else "busy"
    states, packets, alarms, planned = [], [], [], {}
    expected = {(0, -1): code(SOURCE)+literal(bits), (14, -2): code(READ)+str(v)+"111"}
    for k in range(turns):
        t = PERIOD*k
        raw = RAW[state]
        states.append(state)
        status_bit = rule(1-int(raw[2]), 1-int(raw[1]), int(raw[0]))
        payload = "0110" if state == "quiet" else "1100"
        packets.append(str(status_bit)+payload)
        expected[t+24, -11] = code(SEND)+raw
        expected[t+37, -4] = code(GATE)+packets[-1]
        if k == status:
            state, flip = NEXT[state], (t+37, 2)
        if k == packet:
            state, flip = "quiet", (t+37, 3)
        expected[t+41, -22] = code(FORWARD)+RESULT[state]
        planned[t+REPORT] = state == "ready"
        if planned[t+REPORT]:
            alarms.append(t+REPORT)
        state = NEXT[state]
    windows = [(t, j, len(s)) for (t, j), s in expected.items()]
    windows.extend((t, START, len(SPATIAL)) for t in planned)
    windows.extend((t, SENSOR, 1) for t in range(41+PERIOD*turns))
    windows.sort()
    mode, raw = sample(row, windows, backend, flip=flip)
    column = []
    for (t, j, _), s in zip(windows, raw):
        if j == SENSOR:
            column.append(s)
        elif j == START:
            validate(s == SPATIAL, planned[t], ("spatial", t))
        else:
            validate(s, expected[t, j], (t, j))
    events = tuple(starts("".join(column)))
    validate(events, tuple(alarms), "all starts on stationary column")
    return Trace(mode, v, tuple(states), tuple(packets), events, "".join(column))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="*", default=("000", "001"))
    parser.add_argument("--turns", type=int, default=4)
    edit = parser.add_mutually_exclusive_group()
    edit.add_argument("--source", action="store_true")
    edit.add_argument("--packet", type=int)
    edit.add_argument("--status", type=int)
    args = parser.parse_args()
    try:
        for bits in args.bits:
            print(bits, replay(bits, args.turns, source=args.source, packet=args.packet,
                               status=args.status))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
