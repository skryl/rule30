"""A sticky raw answer on the same 26-tick ray for every two-counter table."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.double.live_grid.double_live_grid import Instruction, State
from research.double.live_paths.double_live_paths import read
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two_feedback.overview.two_feedback_compile import fast
from research.two_feedback.five.two_feedback_five import PACKETS
from research.two.five_maps.two_five_maps import latch, tests
from research.two_reach.first.two_reach_first import batch
from research.two_reach.pool.two_reach_pool import cap


def schedule(table, state, h):
    """Return the first h+1 complete stages of the same infinite test tape."""
    if not 0 <= state.pc < len(table) or min(state.x, state.y, h) < 0:
        raise ValueError("invalid start or horizon")
    commands, stops = [], []
    for depth in range(h+1):
        for checks in batch(len(table), state.pc, depth):
            bits = tuple(read(table, state.x, state.y, a) for a in checks)
            commands.extend(tests((bits,)))
        commands.append(latch(True, False))
        stops.append(len(commands))
    return tuple(commands), tuple(stops)


def limit(labels, h):
    return (2*labels+5)*cap(labels, h)+h+1


def prefix(commands):
    """Exact finite section [-38n, 8) of the input. Use only within its cone."""
    commands = tuple(commands)
    turns = tuple(q for c in commands for q in (c, 140453))
    left = fast(turns, 0, 1)[-38*len(commands):] if commands else ""
    return Row(left+f"{PACKETS[4]:08b}"[::-1], -len(left))


class Trace(NamedTuple):
    commands: tuple[int, ...]
    packets: tuple[int, ...]
    high: tuple[bool, ...]


def replay(commands, *, flip=None, backend="auto"):
    """Read the actual input word before each gate and the answer at every check."""
    commands = tuple(commands)
    n = len(commands)
    if flip is not None and flip not in range(n):
        raise ValueError("edit outside test prefix")
    windows = [(26*k, -12*k-19, 27) for k in range(n)]
    windows.append((26*n, -12*n, 8))
    edit = None if flip is None else (26*flip, -12*flip-1)
    _, raw = sample(prefix(commands), windows, backend, flip=edit)
    return Trace(tuple(int(s[:19][::-1], 2) for s in raw[:-1]),
                 tuple(PACKETS.index(int(s[-8:][::-1], 2)) for s in raw),
                 tuple(s[-6] == "1" for s in raw))


MARKER = "1000011100"


def watch(commands, *, backend="auto"):
    """Test the same ten cells in the moving frame on every tick, without a clock.

    The last two ticks can reach two extra left sites. A dummy next test
    fills that margin. The local exclusion proof covers any continuation.
    """
    commands = tuple(commands)
    if not commands:
        return ()
    windows = [(t, -4-6*t//13, 10) for t in range(26*len(commands))]
    _, raw = sample(prefix(commands+(latch(True, False),)), windows, backend)
    return tuple(t for t, bits in enumerate(raw) if bits == MARKER)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("h", type=int)
    args = parser.parse_args()
    p = (Instruction("decX", 0, 1), Instruction("halt"))
    w, ends = schedule(p, State(0, args.x, 0), args.h)
    tr = replay(w)
    assert tr.commands == w
    print(f"{len(w)} tests, {38*len(w)} left cells, through tick {26*len(w)}")
    print(f"stage ends {ends}, bits {tuple(int(tr.high[i]) for i in ends)}")
    print(f"all-tick marker hits {watch(w)}")
    if any(tr.high):
        k = tr.high.index(True)
        print(f"first high at check {k}, tick {26*k}, site {2-12*k}")
