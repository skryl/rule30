"""One five-state packet receiving two independent first-halt event streams.

Each recipe depends only on the numbers of labels, start labels, operand
ranges, plan and requested horizon. Neither table is run by the compiler.
An operation (side, cycle) addresses the left source 0 or right source 1
and one of the six Barrington cycles.
"""

from dataclasses import dataclass
from functools import lru_cache
from itertools import islice
from typing import NamedTuple

from research.double.live_grid.double_live_grid import State
from research.double.live_paths.double_live_paths import read
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two.barrington.two_barrington import script
from research.two.column_machine.two_column_machine import _validate, layout
from research.two_feedback.overview.two_feedback_compile import compact
from research.two_feedback.five.two_feedback_five import DETECTOR, PACKETS, SEAL, SLOTS
from research.two.five_maps.two_five_maps import codes, compile_map
from research.two_reach.first.two_reach_first import dense, term

ORDER = ((0, 0), (1, 2))
EQUALITY = ((0, 5), (1, 3), (0, 4), (1, 2))
DATES = (0, 29, 16, 0, 3, 2, 7, 0, 3, 1, 11, 8, 14, 6, 5, 4,
         8, 4, 0, 10, 9, 21, 2, 12, 1, 1, 0, 4, 0, 3, 12, 0)
TAPS = (57, 19, 38, 59, 57, 58, 53, 60, 60, 62, 48, 51, 39, 54, 56, 58,
        48, 56, 64, 47, 51, 32, 60, 46, 58, 60, 62, 57, 61, 59, 45, 58)


class Shape(NamedTuple):
    labels: int
    pc: int
    size: int

    def limit(self):
        """A complete cutoff for one through five labels."""
        b = self.size
        if self.labels not in range(1, 6) or b < 1 or self.pc not in range(self.labels):
            raise ValueError("expected a covered entry in a one- to five-label shape")
        return (1, b+1, max(3*b, b+3), 40*b, 5*(6*b+25)*(b+5)+5*(6*b+31))[self.labels-1]


@dataclass(frozen=True)
class Job:
    program: tuple
    state: State
    size: int

    def __post_init__(self):
        pc, x, y = self.state
        if not (0 <= pc < len(self.program) and 0 <= x < self.size and 0 <= y < self.size):
            raise ValueError("initial state outside the declared shape")
        _validate(self.program)

    @property
    def shape(self):
        return Shape(len(self.program), self.state.pc, self.size)

    def value(self, atom):
        return int(read(self.program, self.state.x, self.state.y, atom))


@lru_cache(maxsize=64)
def pins(shape, h, cycle):
    """An ordered literal script for one conditional cycle."""
    if h < 0 or cycle not in range(6):
        raise ValueError("invalid stage or cycle")
    blocks = layout(*shape, h)
    return tuple(pin for b in blocks
                 for pin in script(term(b.entries+b.xs+b.ys+(b.last,)), cycle))


def stage(x, y, plan, h):
    """One stage of the dense clock, including its five low closing slots."""
    for side, cycle in plan:
        if side not in (0, 1):
            raise ValueError("expected source 0 or 1")
        src = (x, y)[side]
        for pin in pins(src.shape, h, cycle):
            yield src.value(pin[1]) if isinstance(pin, tuple) else pin
    yield from (0,)*5


def feed(x, y, plan=ORDER):
    h = 0
    while True:
        yield from stage(x, y, plan, h)
        h += 1


def schedule(x, y, horizon, plan=ORDER):
    """Return the first horizon+1 stages and all boundary indices."""
    if horizon < 0:
        raise ValueError("negative source horizon")
    word, stops = [], []
    for h in range(horizon+1):
        word.extend(stage(x, y, plan, h))
        stops.append(len(word))
    return tuple(word), tuple(stops)


def cell(x, y, i, plan=ORDER, state=0):
    """Query a single cell of the horizon-free dense row."""
    k = max(0, (56-i)//57)
    return dense(islice(feed(x, y, plan), k), state)[i]


def trace(x, y, horizon, plan=ORDER, state=0):
    """Replay one uninterrupted Rule 30 cone, reading each closing packet."""
    word, stops = schedule(x, y, horizon, plan)
    _, raw = sample(dense(word, state), [(39*n, -18*n, 8) for n in stops])
    return tuple(PACKETS.index(int(line[::-1], 2)) for line in raw)


def station(x, y, horizon, plan, state, mask):
    """Stationary input with the shorter checked guard and a final selector.

    Bit i of mask enables acceptance from controller state i. A horizon
    covering both sources suffices to test any final condition. A bound
    on x alone suffices for the winning and exact coincidence conditions.
    """
    if state not in range(5) or mask not in range(32):
        raise ValueError("invalid packet or selection mask")
    word, _ = schedule(x, y, horizon, plan)
    queries = tuple(k for b in word for k in SLOTS[b])
    routing = tuple(codes(compile_map(1-(mask >> s & 1) for s in range(5))))
    body = queries+routing+SEAL+(280326,)*41
    n = len(body)
    delay = 8*((7*n+47)//48)
    while True:
        tape = compact(body, delay, 1)
        if tape is not None:
            break
        if delay >= 2048*n:
            raise AssertionError("exhausted the certified uniform guard")
        delay = min(2*delay, 2048*n)
    turns = n+delay
    return Row(tape+f"{PACKETS[state]:08b}"[::-1], -66*turns, "10"), 13*turns+4


def alarm(row, date):
    """All physical occurrences through the start of permanent exclusion."""
    pattern = f"{DETECTOR:0137b}"[::-1]
    _, raw = sample(row, [(t, -64, 137) for t in range(date+24)])
    return tuple(t for t, line in enumerate(raw) if line == pattern)
