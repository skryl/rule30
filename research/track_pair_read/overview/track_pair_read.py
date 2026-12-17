"""Decode a cyclic tag head from two raw photographs of one unedited orbit.

A single raw read outside a command can give a false answer. The trial
schedule here is independent of the initial word and does not follow
command times. It enumerates potential histories and scans an unbounded
range. The reader is external.
"""
from dataclasses import dataclass
from itertools import product

from research.compass_queue.overview.compass_queue import Board, Observer, body, encode, header
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, binary


@dataclass(frozen=True)
class Reading:
    launch: int
    level: int
    first: int
    second: int
    pair: str
    depth: int

    @property
    def head(self):
        return {"10": None, "01": "0", "11": "1"}[self.pair]


def latch(left, right):
    """Return the first nonzero pair from the eastern end."""
    if len(left) != len(right):
        raise ValueError("photographs must cover the same rays")
    for depth, (a, b) in enumerate(zip(reversed(left), reversed(right)), 1):
        if a == "1" or b == "1":
            return a+b, depth
    raise ValueError("short or invalid observation")


def read(row, period, tick, level, backend="auto"):
    if min(tick, level) < 0 or period <= 0:
        raise ValueError("invalid launch")
    unit = period << level
    width = 8*unit
    dates = (tick + 3*unit, tick + 7*unit)
    windows = [(t, t-2-width, width) for t in dates]
    _, (left, right) = sample(row, windows, backend)
    pair, depth = latch(left, right)
    return Reading(tick, level, *dates, pair, depth)


def written(program, proposed):
    """One pass through a proposed deletion word. Never consult the input."""
    table = program.rules
    return "".join(table[i % len(table)]
                   for i, bit in enumerate(binary(proposed)) if bit == "1")


def plan(program, proposed):
    """Return a candidate base tick and scale, or None for excessive output."""
    output = written(program, proposed)
    slots = len(proposed)-len(output)
    if slots < 0:
        return None
    level = 3*len(proposed)
    delay = (1 << level)-body(proposed)-1+(body(output) << (3*slots))
    return Board(0, header(program)).P*delay, level


def trial(program, row, proposed, backend="auto"):
    """Test one candidate on the supplied Rule 30 seed, with no launch oracle."""
    schedule = plan(program, proposed)
    if schedule is None:
        return False
    return read(row, Board(0, header(program)).P, *schedule, backend).pair == "10"


def search(program, row, limit, backend="auto"):
    """Return a shortest proposal within a bound, or None for inconclusive."""
    if limit < 0:
        raise ValueError("negative trial bound")
    for n in range(limit+1):
        for bits in product("01", repeat=n):
            proposed = "".join(bits)
            if trial(program, row, proposed, backend):
                return proposed
    return None


def replay(program, word, count, backend="auto"):
    """Use the existing Queue observer to identify genuine launches."""
    row = encode(program, word, backend)
    bits = header(program)
    machine = Observer(row, len(program.rules), len(bits))
    period = Board(0, bits).P
    answers = []
    for n in range(count):
        r = read(row, period, machine.tick, 3*n, backend)
        event = machine.observe()
        if r.head != event.head.bit:
            raise AssertionError((r, event))
        answers.append(r)
        if r.head is None:
            break
    return answers


if __name__ == "__main__":
    for reading in replay(Program(("0",)), "1", 3):
        print(reading)
