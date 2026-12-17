"""Replay short physical Queue orbits through a train of westbound contacts."""

from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import launch
from research.compass.tally.compass_tally import Board
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Crossing:
    backend: str
    tick: int
    column: int
    lag: int
    columns: tuple[str, ...]
    right: str

    def knock(self, arm):
        t = self.right.index("1", arm)
        return self.columns[0][t+1:t+3] == "11"

    @property
    def passed(self):
        return all(y == "0"*(self.lag+i)+"11" for i, y in enumerate(self.columns))


def crossing(j, b, n, span=0, tail="", data="", *, flip=False, backend="auto"):
    """Start at the panel seed, count to the true launch age, read raw columns."""
    if b not in (0, 1) or min(j, n, span) < 0:
        raise ValueError("expected a bit and nonnegative indices")
    q = Board(0, data)
    k = 3*j+1
    d = q.distance(k)-2
    age = 1+q.P*launch(3*j, str(b)+tail)
    first = age+(q.P << (3*j))
    t = age+((3+8*n)*q.P << (3*j))
    column = t-2-d//2
    specs = [(t+r, column-i, 1, i) for i in range(span+1) for r in range(d//2+i+2)]
    specs += [(t+r, column+1, 1, span+1) for r in range(d//2+1)]
    specs.sort()
    backend, raw = sample(Row(q.header), [p[:3] for p in specs], backend,
                          flip=(first, first-2-d) if flip else None)
    cols = [""]*(span+2)
    for (_, _, _, i), bit in zip(specs, raw):
        cols[i] += bit
    return Crossing(backend, t, column, d//2, tuple(cols[:-1]), cols[-1])


def amplify(j, span, tail="", data="", backend="auto"):
    n = (1 << (2*span))-launch(0, tail) % (1 << (2*span))
    return crossing(j, 0, n, span, tail, data, backend=backend)
