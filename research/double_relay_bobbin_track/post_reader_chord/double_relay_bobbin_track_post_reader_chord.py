"""Small Chord trials with two private launch geometries and one public clock.

The raw check uses a two-rule Quiet source. Each physical row is prepared
independently. Sharing one western tape over all jobs is a Lean result.
"""

from functools import lru_cache
from typing import NamedTuple

from research.double_relay_bobbin_track.beam.double_relay_bobbin_track_beam import _pair, schedule
from research.double_relay_bobbin_track.post_bell.double_relay_bobbin_track_post_bell import HOP, ROUND, SITE, STATION, correction
from research.double_relay_bobbin_track.post_reader.double_relay_bobbin_track_post_reader import trial
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Program, Row
from research.tag_relay_apex.overview.tag_relay_apex_return import tape
from research.track_chime.courier.track_chime_courier import approach, skew

RULES = ("101", "001")
INPUTS = ("010", "110")
PROBES = (2*ROUND+STATION, 3*ROUND+STATION)


def stage(job, size, index):
    if size < 0 or index < 0:
        raise ValueError("nonnegative length and trial required")
    return trial(job, size+index)


def slot(horizon, n, fallback_size):
    if min(horizon, n, fallback_size) < 0:
        raise ValueError("invalid public clock")
    return horizon+1000+n+fallback_size


def align(power, rank, tick, site):
    """One whole-period delay. The moving tap stays at site minus tick."""
    if min(power, rank, tick) < 0 or site <= 164:
        raise ValueError("invalid moving contact")
    delta = correction(power+3*rank, tick, site-164)
    return tick+delta, site+delta


class Trace(NamedTuple):
    tick: int
    site: int
    history: str
    launch: str
    receipt: str
    readings: str


@lru_cache(maxsize=3)
def _supply(hops, backend):
    # The shorter flight needs ten station transitions by the last probe.
    if hops == 0:
        return approach(tape((4,)*11, "", backend), backend)
    control = tape((9, 131), _supply(hops-1, backend), backend)
    return approach(skew(control, backend), backend)


@lru_cache(maxsize=4)
def fixture(word, hops, backend):
    if word not in INPUTS or hops not in (1, 2):
        raise ValueError("choose a listed input and one or two hops")
    plan = schedule(word, RULES, 3)
    tick = (ROUND-HOP)*hops
    site = 164+hops
    # Shift the small moving source and retain every preceding contact.
    cycle = 1 << (plan.command+2)
    lag = (tick-plan.tick-1) % cycle
    shift = site-tick+plan.rank
    z = int(bits(_pair((plan.start-lag) % cycle), plan.rank+1), 2)
    pairs = []
    q = z
    for _ in range(tick):
        pairs.append(q & 3)
        q ^= (q >> 1) | (q >> 2)
    target = _supply(hops, backend)+"0110"
    west = preload(target, tick, pairs, backend)
    row = Row(west+bits(z, plan.rank+1), site-tick-len(west))
    prior = tuple((s+lag, j+lag+shift, b) for s, j, b in plan.prior)
    return row, tick, site, prior


def replay(word, hops, *, flip=False, backend="auto"):
    row, tick, site, prior = fixture(word, hops, backend)
    windows = [(s, j, 1) for s, j, _ in prior]
    windows += [(tick, site-4, 5), (hops*ROUND, 160, 5)]
    windows += [(s, SITE, 1) for s in PROBES]
    _, values = sample(row, windows, backend, flip=(tick, site) if flip else None)
    trace = Trace(tick, site, "".join(values[:-4]), *values[-4:-2], "".join(values[-2:]))
    head = tuple(Program(RULES).states(word, 3))[-1][1][0]
    expected = str(int(head) ^ flip)
    if trace.history != word or trace.launch != "0110"+head:
        raise AssertionError(trace)
    if trace.receipt != "0110"+expected or trace.readings != expected*2:
        raise AssertionError(trace)
    return trace


if __name__ == "__main__":
    print("public probes", PROBES)
    for word in INPUTS:
        for hops in (1, 2):
            print(word, replay(word, hops))
            print(word, "flip", replay(word, hops, flip=True))
