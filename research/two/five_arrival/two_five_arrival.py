"""Physical Compass magnitude selects the duration of a signed arithmetic operation."""

from dataclasses import dataclass
from functools import lru_cache

from research.compass.overview.compass import LEFT, stock
from research.double_tape.overview.double_tape import _natural, _stock
from research.double_tape.geometric.double_tape_geometric import PERIOD, initial17
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two.five_rearm.two_five_rearm import compile_program, launch
from research.two.five_velocity.two_five_velocity import _load, _measure
from research.watch_head.fork.watch_head_fork import undo


def size(n):
    _natural(n)
    return max(0, 576*n-8)


def _border(ray):
    return "".join(str(stock(ray, t)+2*stock(ray+1, t)) for t in range(101))


def control(b, up, backend="auto"):
    """Fixed 7567-cell prefix for every admitted Compass magnitude."""
    body = f"{initial17(b, up):017b}"[::-1]
    return undo(680, body, _border(-7550), backend)+_stock(-7550, 7550)


def record(n, b, up, backend="auto"):
    """A direct Compass record for the signed countdown of length n."""
    c = size(n)
    high = _stock(0, 202*c-5)+"10001" if c else f"{LEFT:031b}"[::-1]
    return Row(control(b, up, backend)+high, -7567)


@lru_cache(maxsize=8)
def _plan(n, b, up, commands, backend):
    c = size(n)
    if c == 0:
        raise ValueError("expected a positive growth limit")
    ray = -940*c
    ready = undo(820*c, control(b, up, backend), _border(ray), backend)
    tape = _load(ready+_stock(ray, -ray-13), backend)
    return compile_program(commands, tape, backend)


def patch(n, b, up, q, commands=(), backend="auto"):
    """The one guarded bit q is inserted after all inversions."""
    return launch(_plan(n, b, up, tuple(commands), backend), q)


@dataclass(frozen=True)
class Opening:
    tick: int
    site: int
    before: int
    hit: int
    after: int


def _openings(tick, site, n):
    for i in range(n+1):
        t = tick+680+PERIOD*i
        j = site-7751+680+PERIOD*i
        yield (t+24, j+24+184, 2)
        yield (t+5911, j+5911+200, 1)
        yield (t+5922, j+5922+184, 2)


def _observe(windows, raw):
    for i in range(0, len(windows), 3):
        tick, site, _ = windows[i+1]
        old, hit, new = raw[i:i+3]
        yield Opening(tick, site, int(old, 2), int(hit), int(new, 2))
        if hit == "1":
            break


def replay_record(n, b, up, backend="auto"):
    windows = list(_openings(0, 0, n))
    _, raw = sample(record(n, b, up, backend), windows, backend)
    return tuple(_observe(windows, raw))


def replay(n, b, up, q, commands=(), backend="auto", flip=False):
    """Sample an uninterrupted cone through the longer branch.

    Reading stops at the first sampled hit, independent of the source.
    Setting flip toggles the actual incoming growth bit at its launch.
    """
    commands = tuple(commands)
    x = patch(n, b, up, q, commands, backend)
    t = sum(d.ticks for d in commands)
    j = t-sum(d.cells for d in commands)
    c = size(n)
    date, site = t+78+820*c, j-65-120*c
    windows = list(_openings(date, site, n))
    _, raw = sample(x, [(t, j, 2), (date, site, 202*c)]+windows, backend,
                    flip=(t, j) if flip else None)
    assert raw[0][1] == "1"
    return int(raw[0][0]), _measure(raw[1]), tuple(_observe(windows, raw[2:]))
