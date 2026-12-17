"""One all-tick moving alarm, with a 65-tick background per source step.

The input is defined cell by cell. No computable bound on its last
non-periodic cell is assumed. See README.md.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.double.live_grid.double_live_grid import Instruction, State
from research.double.live_paths.double_live_paths import read
from research.general.orbits.orbits import sample
from research.general.recurrent.recurrent import LEFT
from research.general.rule30.rule30 import Row
from research.two_feedback.overview.two_feedback_compile import fast
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two_feedback.serial.two_feedback_serial import clock
from research.two.five_maps.two_five_maps import tests
from research.two_reach.first.two_reach_first import batch

ROTATE = 140453
PATTERN = f"{2857:012b}"[::-1]


def candidates(labels, state, depth):
    """The filter only sees the register intervals, never the actual table."""
    for checks in batch(labels, state.pc, depth):
        if all(read((), state.x, state.y, a)
               for a in checks if a[0] in ("first", "second")):
            yield checks


def schedule(table, state, stages):
    """Include depths 0 through stages-1. Stage endpoints are in 13-tick turns."""
    if not 0 <= state.pc < len(table) or min(stages, state.x, state.y) < 0:
        raise ValueError("invalid start or number of stages")
    word, ends = [], []
    for depth in range(stages):
        for checks in candidates(len(table), state, depth):
            bits = tuple(read(table, state.x, state.y, a) for a in checks)
            for op in tests((bits,)):
                word.extend((op, ROTATE))
        word.extend((ROTATE,)*5)
        ends.append(len(word))
    return tuple(word), tuple(ends)


def overhead(labels):
    return 26*(2*labels+5)*(2*labels*labels+2*labels+1)**labels


def prefix(word):
    """The nearest 19 cells per turn are independent of all later stages."""
    word = tuple(word)
    left = fast(word, 0, 1)[-19*len(word):] if word else ""
    return Row(left+f"{PACKETS[4]:08b}"[::-1], -len(left))


def cell(table, state, i):
    """One cell of the unbounded execution, with no horizon parameter."""
    stages = (max(0, -i)+94)//95
    return prefix(schedule(table, state, stages)[0])[i]


def patch(word):
    """A finite cut followed by rotations. Complete only after the last candidate."""
    word = tuple(word)
    radius = 939+211*len(word)
    seam = 180+len(LEFT)*(radius//len(LEFT)+1)
    padded = word+(ROTATE,)*((radius+18)//19-len(word))
    inner = prefix(padded).data[-radius-8:]
    return Row(clock(seam)[radius:][::-1]+inner, -seam, LEFT)


class Trace(NamedTuple):
    commands: tuple[int, ...]
    packets: tuple[int, ...]
    hits: tuple[int, ...]


def replay(word, *, row=None, backend="auto"):
    """One uninterrupted cone. Read every opcode, packet and intermediate alarm."""
    word = tuple(word)
    if row is None:
        # One spare command covers the final marker's two-site margin.
        row = prefix(word+(ROTATE,))
    windows = []
    for t in range(13*len(word)):
        if t % 13 == 0:
            windows.append((t, -19-6*(t//13), 27))
        windows.append((t, -4-6*t//13, 12))
    windows.append((13*len(word), -6*len(word), 8))
    _, raw = sample(row, windows, backend)
    commands, packets, hits = [], [], []
    for k in range(len(word)):
        bits = raw[14*k]
        commands.append(int(bits[:19][::-1], 2))
        packets.append(int(bits[-8:][::-1], 2))
        hits.extend(13*k+i for i, pat in enumerate(raw[14*k+1:14*k+14])
                    if pat == PATTERN)
    packets.append(int(raw[-1][::-1], 2))
    return Trace(tuple(commands), tuple(packets), tuple(hits))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("stages", type=int)
    args = parser.parse_args()
    table = (Instruction("decX", 0, 1), Instruction("halt"))
    u, cuts = schedule(table, State(0, args.x, 0), args.stages)
    report = replay(u)
    assert report.commands == u
    print(f"{len(u)} turns, {19*len(u)} control sites, {13*len(u)} ticks")
    print(f"stage boundaries {tuple(13*k for k in cuts)}")
    print(f"stage packets {tuple(PACKETS.index(report.packets[k]) for k in cuts)}")
    print(f"{PATTERN} hits {report.hits}")
