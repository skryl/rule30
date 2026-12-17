"""Read an entire pending run of pairs from one Rule 30 row.

The two readers take a spatial sample alone. Neither sees a time,
a previous queue, or an input parameter. A short sample raises
IndexError instead of supplying guessed bits.
"""

import argparse
from typing import NamedTuple

from research.compass_growth.counter_race_pair_tag_shift.compass_growth_counter_race_pair_tag_shift import (
    PROGRAM, bit, block, encode, observe, tape,
)
from research.general.orbits.orbits import sample


class Window(NamedTuple):
    start: int
    data: str

    def __getitem__(self, j):
        if not self.start <= j < self.start+len(self.data):
            raise IndexError(f"window misses site {j}")
        return int(self.data[j-self.start])

    def flip(self, j):
        p = j-self.start
        return Window(self.start, self.data[:p]+str(1-self[j])+self.data[p+1:])


class Reading(NamedTuple):
    tape: str
    pairs: int
    east: int
    west: int | None


def boundary(row, start, phase):
    """Find the first eastward discrepancy against a fixed periodic string."""
    j = start
    while row[j] == bit(12+39*phase+j):
        j += 1
    return j


def decode(row):
    """An opening on the unshifted run or through the first two shifted reads."""
    gate, head, _ = observe("".join(str(row[i]) for i in range(3, 12)))
    if not gate:
        raise ValueError("no command opening")
    phase = 9 if gate == 1 else 10
    j = boundary(row, 11, phase)
    a = (j-(3 if gate == 1 else 8))//11
    if head != ("1" if gate == 1 else "0"):
        return Reading(("0" if gate == 1 else "")+"10"*a, a, j, None)
    west = next((-i for i in range(22*(a+1)) if row[-i] != bit(12+39*phase-i)), None)
    if west is None:
        w = "10"*a
    else:
        m = (9-west)//11
        w = "10"*m+"0"+"10"*(a-m)
    return Reading(("0" if gate == 2 else "")+w, a, j, west)


def written(row):
    """A phase-1 output row carrying the extra zero at site 11."""
    j = boundary(row, 12, 0)
    a = (j-8)//11
    return Reading(("0" if row[11] else "")+"10"*a, a, j, None)


class Trial(NamedTuple):
    commands: tuple
    outputs: tuple


def replay(n, marker=None, backend="auto"):
    """Collect a cone, read strips in isolation, then check the ordinary FIFO."""
    word = tape(n, marker)
    # These bounds allocate the replay and specify the proved domain only.
    # The scans below receive just the current window.
    end = 44*block(n) if marker is None else 22*block(marker)+2
    reach = 44*block(n)+32
    steps = range(end+1)
    _, data = sample(encode(word), ((t, -reach, 2*reach+1) for t in steps), backend)
    commands, outputs = [], []
    for t, line in enumerate(data):
        row = Window(-reach, line)
        tick = observe(line[reach+3:reach+12])[0]
        if tick:
            commands.append((t, decode(row)))
        elif t % 22 == 2 and (marker is None or t == end):
            outputs.append((t, written(row), written(row.flip(11))))
    states = list(PROGRAM.states(word, len(commands)))
    for i, (t, reading) in enumerate(commands):
        if i >= len(states) or reading.tape != states[i][1]:
            raise AssertionError(("command tape", i, t, reading))
    for t, reading, edited in outputs:
        j = t//22
        if reading.tape != states[4*j+2][1]:
            raise AssertionError(("post-write tape", j, t, reading))
        if (edited.east, edited.pairs) != (reading.east, reading.pairs):
            raise AssertionError(("output count", t, reading, edited))
        if not (edited.tape == "0"+reading.tape or reading.tape == "0"+edited.tape):
            raise AssertionError(("extra zero", t, reading, edited))
    return Trial(tuple(commands), tuple(outputs))


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("n", type=int)
    cli.add_argument("--marker", type=int)
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    trial = replay(args.n, args.marker, args.backend)
    print("command snapshots", len(trial.commands), "post-write snapshots", len(trial.outputs))
    for t, r in trial.commands[:2]+trial.commands[-4:]:
        print("tick", t, "east", r.east, "west", r.west, "tape", r.tape or "empty")
    t, r, v = trial.outputs[-1]
    print("tick", t, "east", r.east, "tape", r.tape, "flip 11", v.tape)
