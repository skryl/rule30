"""Single-command sprint into a seven-phase receiver.

Default replay uses a small terminal hop. With --absolute the actual
generated bit and its enable arrive at the first positive turn plus
13,577 and 13,578. With --plans only the large itineraries are computed.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.forward_loom.b75_harbor import forward_loom_b75_harbor as harbor
from research.track_chime.sprint import track_chime_sprint as sprint
from research.double_relay_bobbin_track.beam.double_relay_bobbin_track_beam import schedule
from research.double_relay_bobbin_track.latch_duo_east.double_relay_bobbin_track_latch_duo_east import windows
from research.double_relay_bobbin_track.post.double_relay_bobbin_track_post import CASES, RULES, mount
from research.double_relay_bobbin_track.seven_wheel.double_relay_bobbin_track_seven_wheel import LABELS, OPEN, PERIOD, SLOT
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.overview.tag_relay_apex_return import tape
from research.track_chime.courier.track_chime_courier import approach, period
from research.track_chime.sprint.track_chime_sprint import D, Q, Hop

LAST = Hop(161, 129546, (12,))
OFFSET = LAST.width+246


@dataclass(frozen=True)
class Plan:
    pairs: int
    short: int
    regular: int
    elapsed: int

    @property
    def distance(self):
        return 2*self.pairs+(D-1)*self.short+D*(self.regular+1)+LAST.width

    def turn(self, tick):
        return (tick+self.elapsed-PERIOD)//SLOT


def reach(tick):
    """This alternative assigns the turn without knowing the tap."""
    return tick+2097151+Q*((tick+D-1)//D)


def plan(tick, site, *, paced=True):
    if tick % SLOT != 1 or site < 2**60 or not site <= tick <= 2*site:
        raise ValueError("expected a sufficiently distant literal source")
    d = site-OFFSET
    pairs = (D*((tick+D-1)//D)-d)//(D-2) if paced else 0
    short, regular, dt = sprint.route(d-2*pairs, 0)
    p = Plan(pairs, short, regular, 2*pairs*period(391)+dt+LAST.ticks+harbor.ELAPSED)
    result = SLOT*p.turn(tick)
    if p.distance != site-246 or result+PERIOD != tick+p.elapsed or result % 7 != tick % 7:
        raise AssertionError("route or timing")
    if paced and result != reach(tick):
        raise AssertionError("nonuniform clock")
    return p


def tip(tick, absolute):
    if not absolute:
        return Hop(161, 74, (12,))
    # Two smaller physical clocks, both aiming at the same turn.
    if tick == 175:
        return Hop(160, 64858, (12,))
    if tick == 181:
        return Hop(185, 64842, (12,))
    raise ValueError("unsupported demonstration launch date")


@lru_cache(maxsize=4)
def _west(h, lane, backend):
    lower = harbor.west(lane, 0, 0, 0, False, False, "", backend)
    ctrl = tape(h.turns, lower, backend)
    return approach(sprint.shift(h, ctrl, backend), backend)


def replay(tape_word, rank, *, lane=0, flip=False, absolute=False, backend="auto"):
    if (tape_word, rank) not in CASES or lane not in range(3):
        raise ValueError("expected a generated example and a live receiver")
    p = schedule(tape_word, RULES, rank)
    h = tip(p.tick+1, absolute)
    at, raw = mount(p, _west(h, lane, backend))
    site = 246+h.width
    shift = site-at.site
    row = Row(raw.data, raw.start+shift)
    dock = at.tick+h.ticks
    landing = dock+harbor.ELAPSED
    if absolute and landing != SLOT+PERIOD:
        raise AssertionError("clock")
    points = [(t, j+shift, 1) for t, j, _ in p.prior]
    points += [(at.tick, site-4, 5), (dock, 242, 5), (landing, 0, max(WIDTHS)),
               (landing+7, 17, 1), (landing+8, 17, 1)]
    _, reads = sample(row, points, backend, flip=(at.tick, site) if flip else None)
    if reads[:rank] != [str(b) for _, _, b in p.prior]:
        raise AssertionError("earlier command")
    source, packet, label, data, enable = reads[rank:]
    b = int(source[-1]) ^ int(flip)
    if source[:4] != "0110" or packet != "0110"+str(b):
        raise AssertionError("packet")
    i = OPEN[LABELS[lane]][b]
    if not label.startswith(word(PHASES[i], WIDTHS[i])) or data+enable != str(b)+"1":
        raise AssertionError("Harbor gate")
    return at.tick, site, source, landing+7, data+enable


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--absolute", action="store_true")
    ap.add_argument("--plans", action="store_true")
    args = ap.parse_args()
    if args.plans:
        for c in windows("001", "0"*11, 635):
            if c.index in (0, 16, 620, 634):
                lo, hi = (plan(c.tick, j) for j in c.bounds(0))
                print(c.index, lo.turn(c.tick).bit_length(), lo.pairs.bit_length(),
                      hi.pairs.bit_length(), SLOT*lo.turn(c.tick) % 7)
    else:
        for case in CASES:
            for edit in (False, True):
                print(case, edit, replay(*case, absolute=args.absolute, flip=edit))
