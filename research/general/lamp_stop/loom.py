"""Replay the streamed cross-lane output and its fixed stationary alarm.

Program construction never computes the phase. All output letters,
the final phase and the alarm train are sampled from ordinary Rule 30.
A cyclic-tag interpreter and a single-change orbit are separate checks.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.general.trit_latch.trit_latch import PATTERN, TRIT, left
from research.track.spool.track_spool import X, epoch

COMMANDS = ("swap01", "swap12", "merge")
SLOTS = ((1, 0), (2, 1), (3, 0), (4, 1), (5, 0), (7, 0))
PINS = (tuple(range(1, -98, -14)), (14, *range(1, -84, -14)))


def program(word, count):
    """Each letter independently chooses a packet block of the same size."""
    if count < 1:
        raise ValueError("use at least one command group per letter")
    one = "10001010"*count
    zero = "00000000"*(count-1) + "00000201"
    return "".join(one if b == "1" else zero for b in binary(word))


@lru_cache(maxsize=16)
def controller(ticks, width):
    return left(ticks, width)[:width][::-1]


def seed(commands, periods):
    """Prepare just the part of the western half-line in the sampled cone."""
    if periods < 1:
        raise ValueError("use at least one alarm period")
    ticks = 216*len(commands)
    width = 21+17*periods+7
    west = controller(ticks, width)
    packets = "".join(TRIT.packet(COMMANDS[int(k)]) for k in reversed(commands))
    return Row(west+packets+TRIT.states[1], 1-ticks-width)


def source(word, depth):
    """Independent literal eight-appendant execution, through epoch 2d+4."""
    tape = "".join((X[0]+X[int(b)])*(1 << depth) for b in binary(word))
    phase = 4
    for _ in range(2*depth+4):
        tape, phase = epoch(tape, phase)
    return tape, phase


def observe(row, m, periods, backend):
    """Projection depends only on packet count. Check every alarm tick."""
    ticks = 216*m
    end = ticks+21+17*periods-1
    windows = [(t, -6, 8) for t in range(end+1)]
    slots = []
    for k in range(0, m, 8):
        for j, letter in SLOTS:
            a = 1+110*(m-k-j)
            window = (216*(k+j), a-97, 112)
            slots.append((window, letter))
            windows.append(window)
    windows.extend([(ticks, 9, 1), *((ticks+t, 7, 1) for t in range(3))])
    windows.sort()
    name, raw = sample(row, windows, backend)
    data = dict(zip(windows, raw))
    output = []
    for w, letter in slots:
        slot = "".join(data[w][i+97] for i in PINS[letter])
        if "1" in slot:
            output.append(slot)
    tape = "".join(output)
    phase = 4*int(data[ticks, 9, 1])
    gate = "".join(data[ticks+t, 7, 1] for t in range(3))
    hits = tuple(t for t in range(end+1) if data[t, -6, 8] == PATTERN)
    shifted = [(t, -6, 8) for t in range(ticks+2, end+1)]
    _, other = sample(row, shifted, backend, flip=(ticks+2, 7))
    changed = tuple(i for i, s in enumerate(other, ticks+2) if s == PATTERN)
    return Report(name, m, tape, phase, gate, hits, changed)


@dataclass(frozen=True)
class Report:
    backend: str
    packets: int
    tape: str
    phase: int
    gate: str
    hits: tuple
    changed: tuple


def replay(word, depth=0, periods=3, backend="auto"):
    if depth < 0:
        raise ValueError("depth must be nonnegative")
    commands = program(word, 1 << (2*depth+1))
    row = seed(commands, periods)
    result = observe(row, len(commands), periods, backend)
    assert (result.tape, result.phase) == source(word, depth)
    assert result.gate == ("000" if result.phase else "001")
    dates = tuple(216*len(commands)+21+17*k for k in range(periods))
    assert result.hits == (dates if result.phase else ())
    assert result.changed == (() if result.phase else dates)
    return result


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--depth", type=int, default=0)
    parser.add_argument("--periods", type=int, default=3)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    info = replay(args.word, args.depth, args.periods, args.backend)
    print(info.backend, info.packets, "packets", len(info.tape), "raw output bits")
    print("Epoch", 2*args.depth+4, "phase", info.phase, "site 7 at arrival", info.gate)
    print("First pulses", info.hits, "single change", info.changed)
