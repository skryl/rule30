"""Align a selected Duo command with the Harbor receiver.

The large source is timed symbolically, given a calibrated tap. Use
--raw to replay a small generated Quiet source through two real hops.
The small launch dates exercise the gate without the Duo clock.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.double_relay_bobbin_track.seven_wheel import double_relay_bobbin_track_seven_wheel as wheel
from research.forward_loom.b75_harbor import forward_loom_b75_harbor as harbor
from research.double_relay_bobbin_track.beam.double_relay_bobbin_track_beam import schedule
from research.double_relay_bobbin_track.latch_duo_east.double_relay_bobbin_track_latch_duo_east import windows
from research.double_relay_bobbin_track.post.double_relay_bobbin_track_post import CASES, RULES, mount
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.beacon_long.tag_relay_apex_beacon_long import PROBES, SITE, pattern
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import board, compile as bridge
from research.track_chime.beat.track_chime_beat import _wait
from research.track_chime.courier.track_chime_courier import period

PAIR = (4, 0)


@dataclass(frozen=True)
class Flight:
    tick: int
    position: int
    wait: int
    pads: int

    @property
    def hops(self):
        return self.position+self.wait-246

    @property
    def dock(self):
        return self.tick+self.wait+period(self.pads)+period(0)*(self.hops-1)

    @property
    def turn(self):
        return (self.dock+harbor.ELAPSED-wheel.PERIOD)//wheel.SLOT


def plan(rank, tick, position):
    """Do not use the head value to choose the appointment."""
    if rank < 1 or tick < 1 or tick % wheel.SLOT != 1 or position < 248:
        raise ValueError("expected a positive rank, Duo tick and site >=248")
    d = position-246
    wait = (2558626+3884248*d) % wheel.ROUND
    pads = 0
    if 2*wait > 3*rank+3:
        wait = 2
        pads = (391*(d+2)+240022) % 917504
    f = Flight(tick, position, wait, pads)
    if (f.dock+harbor.ELAPSED != wheel.SLOT*f.turn+wheel.PERIOD
            or wheel.SLOT*f.turn % 7 != tick % 7):
        raise AssertionError("appointment")
    return f


def command(c, k, distance):
    if k < 1:
        raise ValueError("positive retry required")
    return plan(c.index, c.date(k), c.site(k, distance))


@lru_cache(maxsize=6)
def _west(lane, full, backend):
    # Compile the phase-zero update of the (4,0) receiver.
    lower = ""
    if full:
        lower = wheel.west(PAIR, 1, 0, backend)
        for _ in range(4):
            lower = _wait(1240, lower, backend)
        update = bridge(wheel.table(PAIR, 0))
        lower = board(update, 0, lower, backend=backend).data[:-WIDTHS[0]]
    return harbor.west(lane, 2, 0, 0, False, False, lower, backend)


@dataclass(frozen=True)
class Trace:
    time: int
    earlier: str
    source: str
    line: str
    state: int | None
    alarm: int | None


def replay(tape, rank, *, lane=1, flip=False, full=False, backend="auto"):
    """One orbit per call, translated so the final read is at column 17."""
    if (tape, rank) not in CASES or lane not in range(3):
        raise ValueError("expected one of the two generated examples and a live lane")
    p = schedule(tape, RULES, rank)
    at, raw = mount(p, _west(lane, full, backend))
    shift = 248-at.site
    row = Row(raw.data, raw.start+shift)
    dock = at.tick+2*period(0)
    landing = dock+harbor.ELAPSED
    probes = tuple(range(7))+PROBES
    mark = dock+harbor.TURN+wheel.MARK
    points = [(t, j+shift, 1) for t, j, _ in p.prior]
    points += [(at.tick+i*period(0), 244-i, 5) for i in range(3)]
    points += [(landing, 0, max(WIDTHS)), (landing+7, 17, 1), (landing+8, 17, 1)]
    if full:
        points.append((dock+harbor.TURN, 0, max(WIDTHS)))
        points.extend((mark+j, SITE, 1) for j in probes)
    _, values = sample(row, points, backend, flip=(at.tick, 248) if flip else None)
    before = "".join(values[:rank])
    if before != "".join(str(b) for _, _, b in p.prior):
        raise AssertionError("earlier commands")
    src, first, last, label, data, enable = values[rank:rank+6]
    b = int(src[-1]) ^ int(flip)
    if src[:4] != "0110" or first != last or last != "0110"+str(b):
        raise AssertionError("relay")
    j = wheel.OPEN[wheel.LABELS[lane]][b]
    if not label.startswith(word(PHASES[j], WIDTHS[j])) or data+enable != str(b)+"1":
        raise AssertionError("handoff")
    state = alarm = None
    if full:
        state = wheel.advance(PAIR, 0, lane, b)
        i = wheel.LABELS[state]
        if not values[rank+6].startswith(word(PHASES[i], WIDTHS[i])):
            raise AssertionError("register")
        match = all(x == pattern()[k] for x, k in zip(values[rank+7:], probes, strict=True))
        if match != (state == 3):
            raise AssertionError("detector")
        if match:
            alarm = mark
    return Trace(landing+7, before, src, data+enable, state, alarm)


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--raw", action="store_true")
    ap.add_argument("--full", action="store_true")
    args = ap.parse_args()
    if args.raw or args.full:
        for case in CASES:
            for edit in (False, True):
                print(case, edit, replay(*case, flip=edit, full=args.full))
    else:
        for c in windows("001", "0"*11, 635):
            if c.head == "1" and c.index >= 600:
                # A lower bound on the site, not an assumed tap.
                f = plan(c.index, c.date(1), c.bounds(1)[0])
                print(c.index, f.hops.bit_length(), f.wait, f.pads, f.turn*wheel.SLOT % 7)
