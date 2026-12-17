"""Replay the addressed Queue contact on a compact empty-header panel.

The phase-4 sender is fitted below the selected ray by solving the
moving columns backwards. The calibration is chosen for a given
contact age. The clock itself is checked on every ordinary tick.
"""
from dataclasses import dataclass

from research.compass.siren.compass_siren import launch
from research.compass.tally.compass_tally import Board, evolve
from research.coupler.overview.coupler import STOCK, PHASE
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch_head_canal.overview.watch_head_canal import COLUMNS, PACKET


def wall(phase):
    return "".join(str(x >> (phase % 13) & 1) for x in COLUMNS)


@dataclass(frozen=True)
class Trial:
    row: Row
    ticks: int
    station: int
    tap: int
    head: int


def prepare(head, suffix="", rank=0, *, depth=None, wait=None):
    if head not in (0, 1) or rank < 0:
        raise ValueError("expected a bit and nonnegative address")
    q = Board(0)
    k = rank+1 if depth is None else depth
    if k <= rank:
        raise ValueError("tap must be below the address")
    dist = q.distance(k)
    delay = (1 << rank) if wait is None else wait
    if delay < 1:
        raise ValueError("expected a positive number of strobes")
    T = q.P*delay
    d = 41*(T+1)
    contact = d+31
    start = contact-T
    initial = q.P*launch(rank, str(head)+suffix)+1
    upper = evolve(3 << dist, initial)
    x = upper
    a, c = [], []
    for _ in range(T):
        a.append(x & 1)
        c.append((x >> 1) & 1)
        x ^= x >> 1 | x >> 2
    if x & 1 != 1-head:
        raise ValueError("the requested date does not select this bit")

    target = wall(PHASE)
    below = []
    for i in range(start-1, 0, -1):
        j = i+T
        bit = (STOCK >> (j-d-1) & 1) if j > d else int(target[(d-j) % 533])
        for t in range(T-1, -1, -1):
            bit ^= a[t] | c[t]
            c[t] = bit
        below.append(str(bit))
        a, c = c, a
    data = "".join(reversed(below))+f"{upper:0{dist+2}b}"[::-1]
    return Trial(Row(data, 1, wall(PHASE+1), "0"), T, d, -dist, head)


def replay(trial, backend="auto", *, flip=False):
    t, d = trial.ticks, trial.station
    first = t+72+129*(d//41)
    end = first+15
    windows = [(i, 0, 17) for i in range(end+1)]
    windows.insert(t+1, (t, d+1, 31))
    edit = (t, d+31) if flip else None
    mode, cells = sample(trial.row, windows, backend, flip=edit)
    contact = int(cells.pop(t+1)[::-1], 2)
    if contact != STOCK | ((1-trial.head) << 30):
        raise AssertionError("wrong prepared contact")
    missed = next((i for i in range(13, end+1) if cells[i][0] != cells[i-13][0]), None)
    hit = next((i for i, v in enumerate(cells) if v[:2] == "01"), None)
    if trial.head ^ flip:
        if (hit, missed) != (first, first+1) or int(cells[first][1:][::-1], 2) != PACKET:
            raise AssertionError("packet failed")
    elif (hit, missed) != (None, None):
        raise AssertionError("spurious early clock break")
    return mode, hit, missed


if __name__ == "__main__":
    for b in (0, 1):
        setup = prepare(b)
        print("head", b, "tap", setup.tap, "contact", setup.ticks)
        print("ordinary", replay(setup))
        print("diagnostic flip", replay(setup, flip=True))
