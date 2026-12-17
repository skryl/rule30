"""All-tick final readout for the four-state Rule 30 station, with fixed tails."""
from dataclasses import dataclass
from functools import lru_cache

from research.double_tape.overview.double_tape import _natural
from research.double_tape.quad.double_tape_quad import INITIAL, table
from research.double_tape.three.double_tape_three import PERIOD, tape
from research.double_tape.three_report.double_tape_three_report import WEST, _terminal, cut
from research.general.orbits.orbits import cone
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row
from research.watch_head.fork.watch_head_fork import undo

KEYS = (1,)+(0,)*23
LIMIT = (len(KEYS)-1)*PERIOD
WIDTH = len(KEYS)*PERIOD+2


@lru_cache(maxsize=4)
def detector(backend="auto"):
    """The same word on [-9698,-1] throughout all runs."""
    return tape(KEYS, backend)+"01"


@dataclass(frozen=True)
class Report:
    row: Row
    ticks: tuple[int, ...]
    date: int
    full: bool = True

    @property
    def erase(self):
        return self.date+PERIOD*len(KEYS)

    def hits(self, through=None, *, backend="auto", flip=None):
        """Evaluate the entire fixed word on every row of the light cone.

        flip=(tick,site) toggles a cell before that tick's observation.
        The all-time result is for the ordinary unedited run.
        """
        if through is None:
            through = self.erase+404 if self.full else self.date
        _natural(through)
        if through > self.date and not self.full:
            raise ValueError("this compact cone stops at the report")
        if flip is not None:
            t, j = flip
            _natural(t)
            if t > through or not -WIDTH-through+t <= j < through-t:
                raise ValueError("edit outside the observed cone")
        word = packed(detector(backend))
        mask = (1 << WIDTH)-1
        x = packed(cone(self.row, -WIDTH-through, through))
        found = []
        for t in range(through+1):
            if flip is not None and flip[0] == t:
                x ^= 1 << (flip[1]+WIDTH+through-t)
            if x >> (through-t) & mask == word:
                found.append(t)
            x ^= x >> 1 | x >> 2
        return found


def _extend(inner, seed, backend):
    """Pull the terminal stock back across the entire computed program.

    The two raw low bits of a single allowed header suffice for inversion
    for all inputs. No selected state, running outputs or verdict are used.
    """
    t = len(inner)
    x = packed(inner) | (seed << t)
    edge = bytearray(t)
    for i in range(t):
        edge[i] = 48+(x & 3)
        x ^= x >> 1 | x >> 2
    tail = _terminal(-cut(t)-2-t)
    return undo(t, tail, edge.decode(), backend)+inner


@dataclass(frozen=True)
class Station:
    headers: tuple[int, ...]
    width: int
    closing: object

    @lru_cache(maxsize=8)
    def _tape(self, program, full, backend):
        inner = self.closing.load(detector(backend)[:-2], backend)
        for op in reversed(program):
            inner = op.load(inner, backend)
        return _extend(inner, self.headers[0], backend) if full else inner

    def patch(self, program, state, *, full=True, backend="auto"):
        """Compile the lower half independently of the state and its history."""
        program = tuple(program)
        if type(state) is not int or not 0 <= state < len(self.headers):
            raise ValueError("invalid station state")
        ticks = [0]
        for op in program:
            if not isinstance(op, type(self.closing)) or op.period > LIMIT:
                raise ValueError("expected a loop of at most 9292 ticks for this station")
            ticks.append(ticks[-1]+op.period)
        lower = self._tape(program, full, backend)
        header = f"{self.headers[state]:0{self.width}b}"[::-1]
        row = Row(lower+header, -2-len(lower), WEST if full else "0", "0")
        result = Report(row, tuple(ticks), ticks[-1]+self.closing.period, full)
        expected = cut(result.erase) if full else -2-result.erase
        if row.start != expected:
            raise AssertionError("stock cut misplaced")
        return result


QUAD = Station(INITIAL, 35, table((0, 1, 1, 1)))
patch = QUAD.patch


if __name__ == "__main__":
    # The first return increments modulo four. The second swaps 0 and 1.
    script = [table((1, 2, 3, 0)), table((1, 0, 2, 3))]
    for q in range(4):
        installation = patch(script, q)
        print(q, "returns", installation.ticks, "first report", installation.hits())
