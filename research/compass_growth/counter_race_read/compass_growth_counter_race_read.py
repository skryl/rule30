"""Decode comparison labels and both amounts directly from a single row."""

import argparse
from dataclasses import dataclass

from research.compass_growth.counter_race.compass_growth_counter_race import MACHINE, bit, encode
from research.general.orbits.orbits import sample
from research.two_ray.overview.two_ray import State


@dataclass(frozen=True)
class Record:
    state: State
    low: int
    high: int
    radius: int


def read(z, radius):
    """Use only fixed sites and the radius about the chosen pivot."""
    if radius < 0:
        raise ValueError("negative radius")
    if z(0):
        pc, p, pivot = (3 if z(1) else 1), 25, 0
    else:
        pc, p, pivot = (2, 12, 12) if z(11) else (0, 12, 0)

    def edge(direction):
        for k in range(radius+1):
            j = pivot+direction*k
            if z(j) != bit(p+j):
                return j
        return None

    l, r = edge(-1), edge(1)
    if l is None or r is None:
        return None
    if pc == 0:
        a, b = (-44-l)//286, (r-14)//143
    elif pc == 2:
        a, b = 0, (r+13)//143-1
    else:
        a, b = (-18-l)//286, (r-1)//143-1 if pc == 1 else 0
    return Record(State(pc, a, b), l, r, max(pivot-l, r-pivot))


def observe(row, tick, backend="auto"):
    """Request successively larger windows without a bound from the operands."""
    radius = 16
    while True:
        raw = sample(row, [(tick, -radius, 2*radius+13)], backend)[1][0]

        def cell(j):
            return int(raw[j+radius])

        record = read(cell, radius)
        if record is not None:
            if read(cell, record.radius-1) is not None or read(cell, record.radius) != record:
                raise AssertionError(("radius", record))
            return record
        radius *= 2


def replay(x, y, backend="auto"):
    row = encode(x, y)
    tick, state = 0, State(0, x, y)
    events = []
    while True:
        rec = observe(row, tick, backend)
        if rec.state != state:
            raise AssertionError(("read", tick, state, rec))
        events.append((tick, rec))
        if rec.state.pc in (2, 3):
            return tuple(events)
        tick += 26 if rec.state.pc == 0 else (260 if rec.state.x else 29)
        state = state.step(MACHINE)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--backend", default="auto",
                        choices=("auto", "python", "scalar", "avx2", "avx512"))
    args = parser.parse_args()
    for t, r in replay(args.x, args.y, args.backend):
        print(t, r)
