"""Five-label stationary compiler. The empty tail is padded to Blind.cap.

Use the time limit only for verification. Neither program execution
nor a supplied halting date enters the encoder.
"""
from argparse import ArgumentParser

from research.double.live_grid.double_live_grid import Instruction, State
from research.general.orbits.orbits import first
from research.two.column.two_column import IDLE, PATTERN, prescribe, wire
from research.two.column_machine.two_column_machine import _blocks, _box, _validate, capacity

TRANSFER = (Instruction("incX", 1), Instruction("incX", 2), Instruction("decY", 0, 3),
            Instruction("decX", 2, 4), Instruction("halt"))


def cap(size):
    if size < 1:
        raise ValueError("capacity must be positive")
    return 5*(6*size+25)*(size+5)+5*(6*size+31)


def schedule(program, state, size=None):
    """Stream the program-specific wires without caching the large frontier."""
    if size is None:
        size = capacity(state)
    if len(program) != 5 or not (0 <= state.pc < 5 and
                                 0 <= state.x < size and 0 <= state.y < size):
        raise ValueError("expected a five-label program and covered initial state")
    _validate(program)
    trials, ends = [], []
    for block in _blocks(5, state.pc, size, cap(size)):
        trials.extend(_box(p, state.pc).trial(program, state.x, state.y) for p in block)
        trials.append(IDLE)
        ends.append(13*len(trials))
    return tuple(trials), tuple(ends)


def complete(program, state, size=None, *, backend="auto"):
    """Return the finite patch, with no stopping-depth parameter."""
    return prescribe(wire(schedule(program, state, size)[0]), backend)


def replay(program, state, size=None, *, backend="auto"):
    """Check first detection on the actual orbit without saving every tick."""
    trials, ends = schedule(program, state, size)
    row = prescribe(wire(trials), backend)
    _, t = first(row, PATTERN, ends[-1], site=-10, backend=backend)
    expected = [13*i+1 for i, a in enumerate(trials) if all(a)]
    if expected != ([] if t is None else [t]):
        raise AssertionError((t, expected))
    return row, ends, t


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--size", type=int)
    args = parser.parse_args()
    r, stops, hit = replay(TRANSFER, State(0, args.x, args.y), args.size)
    print(f"{len(stops)} stages, {stops[-1]} ticks, {len(r.data)} installed sites")
    print(f"first detector hit {hit}")
