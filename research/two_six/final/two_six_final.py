"""One base-six counter instruction with an all-time stationary alarm."""
from argparse import ArgumentParser
from dataclasses import dataclass, replace
from typing import NamedTuple

from research.double_tape.alarm.double_tape_alarm import PATTERN, STATION, finish, mount, src
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two.duplex.two_duplex import load
from research.two_ray.overview.two_ray import State
from research.two_six.overview.two_six import initial
from research.two_six.cell.two_six_cell import sense
from research.two_six.chain.two_six_chain import bus, decode, undo, word

LOOP = (("decY", 1, 0), ("halt",))


def closing(yes, no):
    return 7811+256*no+8*yes


class Trace(NamedTuple):
    commands: tuple[int, ...]
    bits: tuple[int, ...]
    exits: tuple[int, int]     # raw halt flags for false, true
    signal: int
    hits: tuple[int, ...]


@dataclass(frozen=True)
class Board:
    row: Row
    size: int
    labels: int

    @property
    def start(self):
        return 198+finish(self.size+1)

    @property
    def deadline(self):
        return finish(self.size+1)-8

    def set(self, a, b):
        """Only the three launch cells change, even with the alarm mounted."""
        if (a, b) not in ((0, 0), (0, 1), (1, 0)):
            raise ValueError("invalid launch pair")
        i = self.start+1-self.row.start
        ports = f"{int(a)}{int(b)}{int(not a)}"
        return replace(self, row=replace(self.row, data=self.row.data[:i]+ports+self.row.data[i+3:]))

    def handoff(self, k):
        if not 0 <= k <= self.size:
            raise ValueError("handoff outside the instruction")
        return 1+8*k, self.start+1-8*k

    def replay(self, flip=None, *, extra=0, backend="python"):
        """Sample one exact cone. Any optional edit follows that tick's observations."""
        if extra < 0:
            raise ValueError("negative extension")
        change = None if flip is None else self.handoff(flip)
        windows = {}
        for k in range(self.size+1):
            t, j = self.handoff(k)
            windows[k] = (t, j-11, 16)
        t, j = self.handoff(self.size)
        windows["signal"] = (t+7, j-7, 2)
        for u in range(self.deadline+extra+1):
            windows["alarm", u] = (u, STATION, len(PATTERN))
        keys = sorted(windows, key=lambda key: windows[key][0])
        _, data = sample(self.row, (windows[k] for k in keys), backend, flip=change)
        raw = dict(zip(keys, data, strict=True))
        assert all(raw[k][12] == "1" for k in range(self.size+1))
        assert raw["signal"][1] == "1"
        hits = tuple(u for u in range(self.deadline+extra+1) if raw["alarm", u] == PATTERN)
        return Trace(tuple(int(raw[k][11]) for k in range(self.size+1)),
                     tuple(int(raw[k+1][15]) for k in range(self.size)),
                     (int(raw[self.size][5]), int(raw[self.size][0])),
                     int(raw["signal"][0]), hits)

    def result(self, trace):
        """For an ordinary trajectory or an edit at the first handoff."""
        return decode(trace.bits, self.labels)


def prepare(pairs, labels):
    """Prepare the bus, both exits and the detector before setting the NOR pins."""
    words = tuple(word(*p) for p in pairs)+(closing(*pairs[1]) << 2,)
    n = len(words)
    width = 16*n
    packed = undo(load(words), width, 1) | (9 << width)
    # The two extra low sites round the last seven ticks up to one word.
    x = Row(f"{packed:0{width+4}b}"[::-1], src(n)-2)
    return Board(mount(x, src(n), n), n-1, labels)


def install(table, record):
    board = prepare(tuple(bus(table, record)), len(table))
    pc, digits = record
    return board.set(*sense(table[pc][0], digits[0] if digits else 0))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int, nargs="?", default=0)
    parser.add_argument("y", type=int, nargs="?", default=0)
    parser.add_argument("--flip", type=int, help="toggle the live answer after k bus outputs")
    args = parser.parse_args()
    board = install(LOOP, initial(LOOP, State(0, args.x, args.y)))
    trace = board.replay(args.flip, extra=101)
    print(f"{board.size} outputs, first and last handoffs {board.handoff(0)}, {board.handoff(board.size)}")
    print(f"commands {trace.commands}, exits {trace.exits}, signal {trace.signal}")
    if args.flip in (None, 0):
        print(board.result(trace))
    print(f"deadline {board.deadline}, first hit {next(iter(trace.hits), None)}")
