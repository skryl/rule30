"""Length-only rank calendar and four small physical 01u0b flights.

The actual repeated mounting construction is proved in Lean. The tiny
physical cases use a Quiet clock and two earlier ranks 2 and 3.
"""
from dataclasses import dataclass

from research.double_relay_bobbin_track.beam.double_relay_bobbin_track_beam import _date, _pair, schedule
from research.double_relay_bobbin_track.meet.double_relay_bobbin_track_meet import _west
from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Row
from research.track_chime.courier.track_chime_courier import MARK, PINS, SITE, prepare


def align(n, low):
    if min(n, low) < 0:
        raise ValueError("nonnegative round and lower bound required")
    return low+20+(n-low-20) % 40


def deadline(p, m, i, n):
    """Upper bound Cost.endAt from four integers, independent of any digit."""
    if min(p, m, i, n) < 0:
        raise ValueError("lengths, rank and round must be nonnegative")
    period = 1 << (m+13+192*p+284)
    width = 8*m+i*(8*p+12)
    depth = 38+(period << (3*i+1))+34072+i
    date = period*((1 << (3*i+3*width))+(3 << (3*i))+
                   (105 << (3*i+1))+((35*depth) << (3*i+2)))
    return date+64360*(date+38)+482+36181+68144*n+3286


def first_pair(p, m):
    """The next exponential grows beyond explicit integer storage."""
    i = align(0, 8*m)
    return i, align(1, i+deadline(p, m, i, 0)+1000)


@dataclass(frozen=True)
class Trace:
    date: int
    earlier: str
    launch: str
    arrival: str
    matches: tuple


def fixture(appendant, west):
    if appendant in ("001", "101"):
        w, i = "001", 5
    elif appendant in ("0001", "1001"):
        w, i = "111", 4
    else:
        raise ValueError("unknown small appendant")
    p = schedule(w, ("", "", appendant), i)
    t = p.tick+1
    a = t-p.rank
    if a != 165:
        raise AssertionError("wrong delivery geometry")
    # Neither the current bit nor a later one is an input to this calculation.
    permit = p.prior[2][2] & p.prior[3][2]
    z = int(bits(_pair(_date(p.start, p.command)), p.rank+1), 2)
    raw = _west(z, t, west+"01"+str(permit)+"0")
    return p, Row(raw+bits(z, p.rank+1), -p.rank-len(raw))


def replay(appendant, *, flip=None, backend="auto"):
    """A diagnostic edit changes the actual permit or tested digit."""
    if flip not in (None, 163, 165):
        raise ValueError("edit site 163 or 165")
    p, row = fixture(appendant, prepare(1, 0, backend))
    t = p.tick+1
    r = t+64360
    dates = (r+482+36181, r+482+36181+68144)
    readings = [(s, j, 1) for s, j, _ in p.prior]+[(t, 161, 5), (r, 160, 5)]
    readings += [(d+j, SITE, 1) for d in dates for j in tuple(range(7))+PINS]
    _, v = sample(row, readings, backend, flip=(t, flip) if flip else None)
    past = "".join(v[:p.command])
    launch, arrival = v[p.command:p.command+2]
    probe = "".join(v[p.command+2:])
    hits = tuple(d for j, d in enumerate(dates) if probe[16*j:16*j+16] == MARK+"1"*9)
    if past != "".join(str(b) for _, _, b in p.prior):
        raise AssertionError("prior contacts changed")
    u = int(past[2]) & int(past[3])
    b = int(appendant[p.command-3])
    if launch != f"01{u}0{b}":
        raise AssertionError("raw mask or digit")
    out = (u ^ (flip == 163)) & (b ^ (flip == 165))
    if arrival != f"0110{out}" or hits != (dates if out else ()):
        raise AssertionError("unexpected station result")
    return Trace(t, past, launch, arrival, hits)


if __name__ == "__main__":
    for code in ("0001", "1001", "001", "101"):
        print(code, replay(code))
    for site in (163, 165):
        print("101 with flip at", site, replay("101", flip=site))
    i, j = first_pair(3, 1)
    print("calendar for lengths 3 and 1 starts at", i, "next index bits", j.bit_length())
