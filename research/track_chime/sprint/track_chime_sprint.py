"""Fast westward transport and an isolated landing on the Octet aperture."""

from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_home.hidden_tile_holly_home import preload, stock
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beat.tag_relay_apex_beat import baseline
from research.tag_relay_apex.overview.tag_relay_apex_land import supply
from research.tag_relay_apex.overview.tag_relay_apex_lane import panel
from research.tag_relay_apex.launch.tag_relay_apex_launch import load
from research.tag_relay_apex.overview.tag_relay_apex_message import FACE, TICKS, WIDTH, clock
from research.tag_relay_apex.overview.tag_relay_apex_return import period, tape, turn
from research.tag_relay_apex.selvedge_wide.tag_relay_apex_selvedge_wide import stack
from research.track_chime.courier.track_chime_courier import approach
from research.track_chime.octet import track_chime_octet as octet

Q = 146800640
D = 64033661


@dataclass(frozen=True)
class Hop:
    lane: int
    spins: int
    turns: tuple

    @property
    def width(self):
        return 1451 + 7*self.spins - self.lane

    @property
    def ticks(self):
        return 4264 + 10*self.lane + 16*self.spins + sum(map(period, self.turns))

    def label(self, b):
        i = turn(self.spins, (10, 4)[b])
        for k in self.turns:
            i = turn(k, i)
        return i


FAR = Hop(206, 9147488, (0,)*19+(1, 0, 0, 2, 0, 2, 1))
NEAR = Hop(16447, 9149808, (0,)*11+(8, 6, 1))
FINAL = (Hop(35255, 9152495, (11,)), Hop(109742, 9163136, (0,)*4+(1, 0, 0, 8, 1)))


def family(m):
    if m < 0:
        raise ValueError("negative setting")
    return Hop(148, 16*m+10, (12,))


def route(distance, slot):
    """Run lengths and elapsed time, including the fixed last-hop correction."""
    if distance < D*D or slot not in (0, 1):
        raise ValueError("expected distance >= D squared and slot zero or one")
    hops = (distance+D-1)//D
    short = D*hops-distance
    return short, hops-short-1, Q*hops+1048576*slot+octet.ARRIVAL


def mismatch(slot):
    """Return the incompatible samples at x=-884 on the two prescribed pasts."""
    h = FINAL[slot]
    j = (0, 2)[slot]
    t = period(h.turns[-1])-octet.ARRIVAL+j-662
    return j, stock(95-515+11*90+10*t), baseline(j)


def shift(h, future, backend):
    spins, edges = stack(h.spins, backend)
    y = preload(future, len(edges), edges, backend)+spins
    y = preload(supply(y, backend), TICKS, clock(), backend)
    dist, date = 1736+9*h.lane, 1500+10*h.lane
    rim = tuple(stock(75+11*t-dist-2)+2*stock(75+11*t-dist-1) for t in range(101))
    west = preload(y+word(FACE, WIDTH)[:-2], date, rim, backend)
    return load(west+panel(h.lane), backend)


@lru_cache(maxsize=3)
def install(h, repeats, target, backend):
    """Finite controller for the smaller raw demonstration."""
    face, trace = octet.controls()
    y = preload(target, len(trace), trace, backend)+face
    for _ in range(repeats):
        y = approach(shift(h, tape(h.turns, y, backend), backend), backend)
    if len(y) != len(target)+len(face)+(h.ticks+h.width)*repeats:
        raise AssertionError("installation length")
    return y


def replay(b, m=500, repeats=1, *, east="", right="0", backend="auto"):
    """Check raw hops, payload recovery and the Octet label on an unedited cone."""
    if b not in (0, 1) or repeats < 1:
        raise ValueError("expected a bit and a positive hop count")
    h = family(m)
    target = "1101101001"
    west = install(h, repeats, target, backend)
    source = octet.PORT+h.width*repeats
    row = Row(west+"0110"+str(b)+east, source-len(west), right=right)
    t = 0
    checks = []
    for n in range(repeats):
        x = source-h.width*n
        checks.append((t, x, "0110"+str(b)))
        i = (10, 4)[b]
        checks.append((t+482, x-160, word(PHASES[i], WIDTHS[i])))
        i = turn(h.spins, i)
        checks.append((t+4264+10*h.lane+16*h.spins, x-h.width, word(PHASES[i], WIDTHS[i])))
        t += h.ticks
        i = h.label(b)
        checks.append((t, x-h.width, word(PHASES[i], WIDTHS[i])))
    checks.append((t, octet.PORT, "0110"+str(b)))
    label = octet.HIGH if b else octet.LOW
    checks.append((t+octet.TICKS, -len(target), target+word(PHASES[label], WIDTHS[label])))
    engine, values = sample(row, [(t, x, len(p)) for t, x, p in checks], backend)
    for check, actual in zip(checks, values):
        if actual != check[2]:
            raise AssertionError((check, actual))
    return engine, source+4, t, label


if __name__ == "__main__":
    from argparse import ArgumentParser
    args = ArgumentParser(description=__doc__)
    args.add_argument("--setting", type=int, default=500)
    args.add_argument("--hops", type=int, default=1)
    opts = args.parse_args()
    for v in (0, 1):
        print(v, replay(v, opts.setting, opts.hops), flush=True)
