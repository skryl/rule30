"""A stationary 24-sample alarm following an arbitrary courier flight."""
from dataclasses import dataclass
from functools import lru_cache

from research.double_relay_bobbin_track.post_bugle.double_relay_bobbin_track_post_bugle import Order, western
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beacon.tag_relay_apex_beacon import detect
from research.tag_relay_apex.overview.tag_relay_apex_return import tape
from research.track_chime.courier.track_chime_courier import SITE, approach, skew

OFFSET = 191329
HOP = 64360
PERIOD = 138628


def listen(column, *, dense=False):
    """All matching starts, without access to the launch distance."""
    return tuple(t-OFFSET for t in detect(column, dense=dense)
                 if t >= OFFSET and column[t-OFFSET] == "1"
                 and column[t-OFFSET+HOP:t-OFFSET+HOP+2] == "11")


@lru_cache(maxsize=6)
def control(hops, rounds, backend):
    z = western((Order(),)*rounds, backend)
    for _ in range(hops):
        z = approach(skew(tape((9, 131), z, backend), backend), backend)
    return z


def board(hops, a, b, *, rounds=2, east="", backend="auto"):
    if hops < 1 or rounds < 2 or a not in (0, 1) or b not in (0, 1):
        raise ValueError("positive hop count, two or more visits and two bits required")
    z = control(hops, rounds, backend)
    return Row(z+f"01{int(a)}0{int(b)}"+east, 160+hops-len(z))


@dataclass(frozen=True)
class Flight:
    launched: str
    gates: tuple
    starts: tuple
    candidates: tuple


def replay(hops, a, b, *, rounds=2, east="", backend="auto", edit=False):
    """Sample each physical gate before the optional receipt edit."""
    x = board(hops, a, b, rounds=rounds, east=east, backend=backend)
    arrival = HOP*hops
    end = arrival+PERIOD*rounds

    def points():
        yield 0, 160+hops, 5
        for t in range(end+5241):
            if t >= arrival and (t-arrival) % PERIOD == 0:
                yield t, 160, 5
            yield t, SITE, 1

    _, raw = sample(x, points(), backend, flips=((arrival, 164),) if edit else ())
    launch, *gates = (z for z in raw if len(z) == 5)
    column = "".join(z for z in raw if len(z) == 1)
    hits = listen(column)
    if hits != listen(column, dense=True):
        raise AssertionError("sparse and consecutive tests disagree")
    result = int(a) & int(b)
    after = result ^ int(edit)
    if gates != ["0110"+str(result)]+["0110"+str(after)]*rounds:
        raise AssertionError(("wrong receiver", gates))
    wanted = tuple(arrival+482+PERIOD*m for m in range(rounds-1)) if after else ()
    if hits != wanted:
        raise AssertionError((hits, wanted))
    return Flight(launch, tuple(gates), hits, detect(column))


if __name__ == "__main__":
    print("active", replay(3, 1, 1, rounds=3))
    print("receipt edit", replay(3, 1, 1, rounds=3, edit=True))
