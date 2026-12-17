"""Input-independent site-15 sampling of aligned Courier flights.

Run four manageable physical tests on a short Quiet source. Arithmetic
checks cover the clock correction and the first universal round.
"""
from dataclasses import dataclass
from functools import lru_cache

from research.double_relay_bobbin_track.beam.double_relay_bobbin_track_beam import _pair, schedule
from research.double_relay_bobbin_track.post_resume.double_relay_bobbin_track_post_resume import align
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload
from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Row
from research.track_chime.courier.track_chime_courier import prepare

ROUND = 85180
HOP = 64360
STATION = 482
SITE = 15
CASES = ("0001", "1001", "001", "101")


def adjust(exponent, z):
    """Choose fewer than 21295 extra whole retries."""
    if exponent < 0 or z < 0:
        raise ValueError("nonnegative arguments required")
    return (-z*16866*pow(10648, exponent, 21295)) % 21295


def correction(exponent, t, k):
    if min(exponent, t, k) < 0 or t % 4:
        raise ValueError("nonnegative inputs and a 4-aligned date required")
    z = (t+HOP*k)//4
    return (4 << exponent)*adjust(exponent, z)


def bound(i):
    """Bell.bound for one explicitly representable rank."""
    period = 1 << (i+13+192*i+284)
    width = 8*i+i*(8*i+12)
    depth = 38+(period << (3*i+1))+34072+i
    basic = period*((1 << (3*i+3*width))+(3 << (3*i))+
                    (105 << (3*i+1))+((35*depth) << (3*i+2)))
    cap = basic+period*(21295 << (3*i+2))
    return i+cap+HOP*(cap+38)+STATION


def first():
    """The next round is too large for a direct exponentiation."""
    i = align(0, 0)
    stop = ROUND*bound(i)+STATION
    return i, stop, align(1, stop+1000)


@dataclass(frozen=True)
class Trace:
    earlier: str
    contact: str
    arrival: str
    bits: str


@lru_cache(maxsize=4)
def fixture(code, backend):
    if code not in CASES:
        raise ValueError("unknown short appendant")
    w, i = ("001", 5) if len(code) == 3 else ("111", 4)
    p = schedule(w, ("", "", code), i)
    # Translate the small source to site 165. A cyclic initial Quiet
    # age and whole tap turns give a common launch at tick 20,820.
    t = ROUND-HOP
    cycle = 1 << (i+2)
    _, lag = divmod(t-p.tick-1, cycle)
    shift = 165-t+p.rank
    z = int(bits(_pair((p.start-lag) % cycle), p.rank+1), 2)
    pairs = []
    q = z
    for s in range(t):
        pairs.append(q & 3)
        if s+1 < t:
            q ^= (q >> 1) | (q >> 2)
    permit = p.prior[2][2] & p.prior[3][2]
    target = prepare(1, 0, backend)+"01"+str(permit)+"0"
    raw = preload(target, t, pairs, backend)
    row = Row(raw+bits(z, p.rank+1), 165-t-len(raw))
    prior = tuple((s+lag, j+lag+shift, b) for s, j, b in p.prior)
    return row, prior


def replay(code, *, flip=None, backend="auto"):
    if flip not in (None, 163, 165):
        raise ValueError("edit at site 163 or 165")
    row, prior = fixture(code, backend)
    t = ROUND-HOP
    windows = [(s, j, 1) for s, j, _ in prior]
    windows += [(t, 161, 5), (ROUND, 160, 5),
                (ROUND+STATION, SITE, 1), (2*ROUND+STATION, SITE, 1)]
    _, v = sample(row, windows, backend, flip=None if flip is None else (t, flip))
    earlier = "".join(v[:-4])
    launch, receipt, low, high = v[-4:]
    if earlier != "".join(str(b) for _, _, b in prior):
        raise AssertionError("changed earlier contacts")
    permit = int(earlier[2]) & int(earlier[3])
    b = int(code[len(prior)-3])
    if launch != f"01{permit}0{b}":
        raise AssertionError("wrong permit or generated digit")
    out = str((permit ^ (flip == 163)) & (b ^ (flip == 165)))
    if receipt != "0110"+out or low != out or high != out:
        raise AssertionError("bad stationary response")
    return Trace(earlier, launch, receipt, low+high)


if __name__ == "__main__":
    for case in CASES:
        print(case, replay(case))
    for site in (163, 165):
        print("101 with edit at", site, replay("101", flip=site))
    rank, stop, next_rank = first()
    print("first global rank", rank, "probe bits", stop.bit_length(),
          "second rank bits", next_rank.bit_length())
