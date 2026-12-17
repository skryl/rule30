"""Recurring fixed-site gate readings with unbounded programmed waits."""
from dataclasses import dataclass
from functools import lru_cache

from research.double_relay_bobbin_track.post_cue.double_relay_bobbin_track_post_cue import first_break
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload, stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import SPIN
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.overview.tag_relay_apex_land import supply
from research.tag_relay_apex.overview.tag_relay_apex_lane import panel
from research.tag_relay_apex.launch.tag_relay_apex_launch import load
from research.tag_relay_apex.overview.tag_relay_apex_message import FACE, TICKS, WIDTH, clock
from research.tag_relay_apex.overview.tag_relay_apex_return import SPIN_CLOCK, distance, tape
from research.track_chime.courier.track_chime_courier import SITE, approach, skew


@dataclass(frozen=True)
class Order:
    waits: int
    invert: bool

    def __post_init__(self):
        if self.waits < 0:
            raise ValueError("expected a nonnegative wait count")

    @property
    def duration(self):
        return 250848+17982*self.waits


@dataclass(frozen=True)
class Reading:
    cue: int
    reply: int
    bit: int
    mark: int
    next: int

    @property
    def pulse(self):
        return self.reply if self.bit else self.mark+1339


def pulses(column, armed=0):
    """Emit a high at its actual time, even if the recording stops there."""
    t = armed
    while t < len(column):
        c = first_break(column, t)
        if c is None or c+22148 >= len(column):
            return
        if column[c+22148] == "1":
            yield c+22148
        for j in range(c+55053, len(column), 17982):
            if column[j] == "1":
                if j+1339 >= len(column):
                    return
                if column[j+1339] == "1":
                    yield j+1339
                t = j+52554
                break
        else:
            return


def read(column, armed=0):
    """The receiver sees only one binary column from the Rule 30 orbit."""
    t = armed
    while t < len(column):
        c = first_break(column, t)
        if c is None:
            return
        for j in range(c+55053, len(column), 17982):
            if column[j] == "1":
                if j+1339 >= len(column):
                    return
                if column[c+22148] == column[j+1339]:
                    raise ValueError("expected one high in the two reply slots")
                t = j+52554
                yield Reading(c, c+22148, int(column[c+22148]), j, t)
                break
        else:
            return


def shift(k, y, backend):
    """An Apex return 162 sites east of its original aperture."""
    n = distance(k)+162
    for _ in range(k):
        y = preload(y, 16, SPIN_CLOCK, backend)+word(SPIN, 23)
    material = preload(supply(y, backend), TICKS, clock(), backend)
    dist, date = 1736+9*n, 1500+10*n
    rim = tuple(stock(75+11*t-dist-2)+2*stock(75+11*t-dist-1) for t in range(101))
    west = preload(material+word(FACE, WIDTH)[:-2], date, rim, backend)
    return load(west+panel(n), backend)


def lay(d, y, backend):
    """Compile a western block without access to the gate value."""
    turns = (6, 2, 3, 14) if d.invert else (6, 1, 3, 15)
    q = shift(turns[-1], y, backend)
    prefix = (4, 4, 4)+(15,)*d.waits+turns[:-1]
    z = approach(tape(prefix, q, backend), backend)
    for _ in range(2):
        z = approach(skew(tape((9, 131), z, backend), backend), backend)
    if len(z)-len(y) != d.duration:
        raise AssertionError("support")
    return z


@lru_cache(maxsize=4)
def western(orders, backend):
    y = ""
    for d in reversed(orders):
        y = lay(d, y, backend)
    return y


def board(orders, b, backend="auto"):
    if b not in (0, 1):
        raise ValueError("expected a bit")
    y = western(tuple(orders), backend)
    return Row(y+"0110"+str(int(b)), 162-len(y))


def replay(orders, bit, *, armed=0, edit=None, backend="auto"):
    """Read a finite prefix on a single orbit, with optional gate intervention."""
    if not orders or not 0 <= armed <= 14521:
        raise ValueError("expected at least one visit and an in-window arming tick")
    if edit is not None and not 0 <= edit < len(orders):
        raise ValueError("expected a valid visit for the diagnostic edit")
    x = board(orders, bit, backend)
    times = [0]
    for d in orders:
        times.append(times[-1]+d.duration)
    flips = () if edit is None else ((times[edit], 166),)
    def points():
        for i in range(len(orders)):
            yield times[i], 162, 5
            for t in range(times[i], times[i+1]):
                yield t, SITE, 1
        yield times[-1], 162, 5
    _, raw = sample(x, points(), backend, flips=flips)
    column = "".join(z for z in raw if len(z) == 1)
    observed = tuple(read(column, armed))
    if tuple(pulses(column, armed)) != tuple(r.pulse for r in observed):
        raise AssertionError("live pulses")
    ports = [z for z in raw if len(z) == 5]
    if any(z[:4] != "0110" for z in ports):
        raise AssertionError(("physical port", ports))
    gates = [z[-1] for z in ports]
    if len(observed) != len(orders):
        raise AssertionError(("visit count", observed))
    for i, (d, r) in enumerate(zip(orders, observed)):
        if int(gates[i]) != bit:
            raise AssertionError(("unmodified gate sample", i, gates))
        bit ^= i == edit
        if r != Reading(times[i]+143241, times[i]+165389, bit,
                        times[i+1]-52554, times[i+1]):
            raise AssertionError(("raw reply", i, r))
        bit ^= d.invert
    if int(gates[-1]) != bit:
        raise AssertionError("returned gate bit")
    return observed


if __name__ == "__main__":
    program = (Order(0, True), Order(2, False))
    for message in replay(program, 0, armed=14521):
        print(message, "pulse", message.pulse)
