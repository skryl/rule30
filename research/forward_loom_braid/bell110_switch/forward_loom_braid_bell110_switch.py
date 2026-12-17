"""A stationary three-state controller with a fourth, absorbing alarm state."""

from research import REPO_ROOT
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache
from itertools import product
from pathlib import Path
from re import findall

from research.forward_loom_braid.bell110.forward_loom_braid_bell110 import RECEIVE, SEND
from research.forward_loom_braid.bell110_clock.forward_loom_braid_bell110_clock import SENSOR, START, WORD, hits
from research.forward_loom_braid.bell110_dock.forward_loom_braid_bell110_dock import OUTWARD, PERIOD, _block, _flight, tape
from research.forward_loom_braid.bell110_clock.forward_loom_braid_bell110_literal import LEFT, ROW_WORD
from research.forward_loom_braid.pulse110.forward_loom_braid_pulse110 import station
from research.hidden_tile.holly.hidden_tile_holly import word
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

SYMBOLS = ".xrm!"
STATES = "A!BC"
COMMAND = dict(zip(SYMBOLS, (85066, 84400, 71348, 72260, 64162)))
MOVES = dict(zip(SYMBOLS, ("A!BC", "A!CB", "B!CA", "A!CC", "!!BC")))
BYTE = dict(zip(SYMBOLS, ((176, 16, 32, 0), (112, 144, 168, 32),
                          (160, 52, 168, 112), (176, 140, 192, 192),
                          (180, 208, 160, 196))))
STAGE = dict(zip(STATES, ("000", "000", "111", "001")))
DATA = REPO_ROOT/"Rule30"/"ForwardLoomBraidBell110SwitchData.lean"


def step(cmd, s):
    return MOVES[cmd][STATES.index(s)]


@lru_cache(maxsize=1)
def library():
    """Five laps for each of the 64 maps preserving the absorbing state."""
    words = {}
    for length in range(6):
        for ops in product(SYMBOLS, repeat=length):
            key = "ABC"
            for op in ops:
                key = "".join(step(op, s) for s in key)
            words.setdefault(key, "".join(ops).ljust(5, "."))
    return words


def compile_map(images):
    """Give the images of A, B, C in that order. The image of ! is always !."""
    if images not in library():
        raise ValueError("use three letters from A, B, C, !")
    return library()[images]


@lru_cache(maxsize=16)
def controls(program, backend="auto"):
    if any(q not in SYMBOLS for q in program):
        raise ValueError("invalid command")
    y = tape(1, backend=backend)[-2250:]
    for q in reversed(program):
        y = _block(y, SEND, 26, 17, backend)
        y = _block(y, COMMAND[q], 17, 12, backend)
        y = _flight(y, backend)
        y = _block(y, OUTWARD, 28, 18, backend)
        y = _block(y, RECEIVE, 31, 22, backend)
    return y


def board(program, start="A", *, east="", right="0", backend="auto"):
    if start not in STAGE:
        raise ValueError("invalid initial state")
    data = station(STAGE[start])+str(int(start == "A"))
    y = controls(program, backend)
    return Row(y+data+binary(east), -9-len(y), right=right)


@dataclass(frozen=True)
class Trace:
    backend: str
    states: str
    gate_bytes: tuple[int, ...]
    stop_pulses: tuple[int, ...]
    marks: tuple[int, ...]
    starts_checked: int


def replay(program="r!..", start="C", *, cancel=None, east="", right="0", backend="auto"):
    """Optionally suppress one actual selected stop by flipping just site 2."""
    row = board(program, start, east=east, right=right, backend=backend)
    states, pulses, gates, marks = [start], [], [], []
    if cancel is not None and cancel not in range(len(program)):
        raise ValueError("cancel must name a selected trip")
    checks = {}
    for k, q in enumerate(program):
        t, s = PERIOD*k, states[-1]
        byte = BYTE[q][STATES.index(s)]
        gates.append(byte)
        checks[t+69919, -26, 34] = word(SEND, 26)+word(byte, 8)
        selected = q == "!" and s == "A"
        if selected:
            pulses.append(t+69919)
        if k == cancel and not selected:
            raise ValueError("cancel must name a selected trip")
        states.append(s if k == cancel else step(q, s))
    for k, s in enumerate(states):
        t = PERIOD*k
        checks[t, -40, 39] = word(RECEIVE, 31)+station(STAGE[s])
        if s in "A!":
            checks[t, -1, 1] = str(int(s == "A"))
        if s == "!":
            marks.append(t+START)
    # Include the first possible alarm following the last instruction.
    count = PERIOD*len(program)+START+1
    probes = [(t, LEFT, len(ROW_WORD)) for t in range(count)]
    probes += [(count+i, SENSOR, 1) for i in range(len(WORD)-1)]
    probes.extend(checks)
    probes.sort()
    change = None if cancel is None else (PERIOD*cancel+69919, 2)
    name, values = sample(row, probes, backend=backend, flip=change)
    found, col = [], []
    for p, cells in zip(probes, values, strict=True):
        if p[1] == LEFT:
            if cells == ROW_WORD:
                found.append(p[0])
            col.append(cells[SENSOR-LEFT])
        elif p[1] == SENSOR:
            col.append(cells)
        elif cells != checks[p]:
            raise AssertionError((p, cells, checks[p]))
    vertical = hits("".join(col))
    if found != marks or vertical != tuple(marks):
        raise AssertionError((found, vertical, marks))
    return Trace(name, "".join(states), tuple(gates), tuple(pulses), vertical, count)


def check_strip(backend="auto"):
    """Reproduce both certificate words for each of the five commands."""
    pairs = []
    for q in SYMBOLS:
        probes = [(68971, -2848, 3285)]+[(t, SENSOR, 1) for t in range(68971, 70941)]
        _, raw = sample(board(q, backend=backend), probes, backend=backend)
        pairs.append((int(raw[0][::-1], 2), int("".join(raw[:0:-1]), 2)))
    text = DATA.read_text(encoding="utf-8")
    if [int(s, 16) for s in findall(r"=> (0x[0-9a-f]+)", text)] != [
            pair[i] for i in (0, 1) for pair in pairs]:
        raise AssertionError("switch strip data differs from the orbit")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", nargs="?", default="r!..")
    parser.add_argument("--start", choices=STATES, default="C")
    parser.add_argument("--cancel", type=int)
    parser.add_argument("--check-strip", action="store_true")
    args = parser.parse_args()
    if args.check_strip:
        check_strip()
        print("Lean strip data matches")
    print(replay(args.program, args.start, cancel=args.cancel))


if __name__ == "__main__":
    main()
