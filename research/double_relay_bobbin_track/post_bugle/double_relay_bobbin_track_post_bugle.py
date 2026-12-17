"""Unarmed all-tick detector on repeated variable-duration gate instructions."""
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload, stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import SPIN
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beacon.tag_relay_apex_beacon import detect, starts
from research.tag_relay_apex.overview.tag_relay_apex_land import supply
from research.tag_relay_apex.overview.tag_relay_apex_lane import panel
from research.tag_relay_apex.launch.tag_relay_apex_launch import load
from research.tag_relay_apex.overview.tag_relay_apex_message import FACE, TICKS, WIDTH, clock
from research.tag_relay_apex.overview.tag_relay_apex_return import SPIN_CLOCK, distance, tape
from research.track_chime.courier.track_chime_courier import SITE, approach


@dataclass(frozen=True)
class Order:
    waits: int = 0
    invert: bool = False
    admit_high: bool = True
    admit_low: bool = False

    def __post_init__(self):
        if self.waits < 0:
            raise ValueError("expected a nonnegative wait count")

    @property
    def duration(self):
        return 138628+17982*self.waits


@dataclass(frozen=True)
class Report:
    starts: tuple
    gates: tuple
    times: tuple
    candidates: int


def shift(k, y, backend):
    """An Apex return 160 sites east of its original aperture."""
    n = distance(k)+160
    for _ in range(k):
        y = preload(y, 16, SPIN_CLOCK, backend)+word(SPIN, 23)
    material = preload(supply(y, backend), TICKS, clock(), backend)
    dist, date = 1736+9*n, 1500+10*n
    rim = tuple(stock(75+11*t-dist-2)+2*stock(75+11*t-dist-1) for t in range(101))
    west = preload(material+word(FACE, WIDTH)[:-2], date, rim, backend)
    return load(west+panel(n), backend)


def lay(d, y, backend):
    prefix = (5, 1, 0, 4) if d.admit_high else (5, 0, 4, 1)
    if d.admit_low:
        suffix = (6, 2, 3, 14) if d.invert else (6, 1, 3, 15)
    else:
        suffix = (1, 7, 4, 13) if d.invert else (0, 11, 5, 9)
    sequence = prefix+(15,)*d.waits+suffix[:-1]
    z = approach(tape(sequence, shift(suffix[-1], y, backend), backend), backend)
    if len(z)-len(y) != d.duration:
        raise AssertionError("support")
    return z


@lru_cache(maxsize=4)
def western(orders, backend):
    # Preserve all 5242 samples of every start before the final visit.
    y = lay(Order(), "", backend)[-6286:]
    for d in reversed(orders):
        y = lay(d, y, backend)
    return y


def board(orders, bit, backend="auto"):
    if bit not in (0, 1):
        raise ValueError("expected a bit")
    y = western(tuple(orders), backend)
    return Row(y+"0110"+str(int(bit)), 160-len(y))


def replay(orders, bit, *, edit=None, backend="auto"):
    """Test every start through the last full instruction on one orbit."""
    if not orders or (edit is not None and not 0 <= edit < len(orders)):
        raise ValueError("expected at least one instruction and a valid optional edit")
    x = board(orders, bit, backend)
    times = [0]
    for d in orders:
        times.append(times[-1]+d.duration)

    def points():
        for i in range(len(orders)):
            yield times[i], 160, 5
            for t in range(times[i], times[i+1]):
                yield t, SITE, 1
        yield times[-1], 160, 5
        for t in range(times[-1], times[-1]+5241):
            yield t, SITE, 1

    flips = () if edit is None else ((times[edit], 164),)
    _, raw = sample(x, points(), backend, flips=flips)
    column = "".join(z for z in raw if len(z) == 1)
    hits = detect(column)
    if detect(column, dense=True) != hits:
        raise AssertionError("the sparse and consecutive detectors disagree")
    gates = tuple(z for z in raw if len(z) == 5)
    wanted = []
    for i, d in enumerate(orders):
        if gates[i] != "0110"+str(int(bit)):
            raise AssertionError(("physical gate", i, gates[i]))
        bit ^= i == edit
        if bit and d.admit_high:
            wanted.append(times[i]+53183)
        elif not bit and d.admit_low:
            wanted.append(times[i]+87427+17982*d.waits)
        bit ^= d.invert
    if gates[-1] != "0110"+str(int(bit)):
        raise AssertionError(("returned gate", gates[-1]))
    if hits != tuple(wanted):
        raise AssertionError(("unexpected matches", hits, wanted))
    return Report(hits, gates, tuple(times), len(starts(column)))


if __name__ == "__main__":
    p = (Order(), Order(1), Order())
    print("ordinary", replay(p, 0))
    print("intervention", replay(p, 0, edit=1))
