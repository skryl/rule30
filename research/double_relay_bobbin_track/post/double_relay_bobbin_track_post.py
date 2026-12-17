"""Route one generated moving head to a fixed-site recurring detector.

The small replay uses Quiet for manageable physical times and an unpadded
Courier. The eight-phase TrackLanding dates are evaluated symbolically.
No computation here selects an unbounded sequence of dispatches.
"""
from dataclasses import dataclass

from research.double_relay_bobbin_track.beam.double_relay_bobbin_track_beam import Plan, _date, _pair, schedule
from research.double_relay_bobbin_track.meet.double_relay_bobbin_track_meet import _west
from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import bits
from research.general.rule30.rule30 import Row
from research.track_chime.courier.track_chime_courier import MARK, PINS, SITE, period, prepare
from research.track.clock_repeat.track_clock_repeat import latch
from research.track.landing.track_landing import Window
from research.track.signal.track_signal import encode
from research.track.uniform.track_uniform import visits

RULES = ("", "0", "001")
CASES = (("111", 4), ("001", 5))


@dataclass(frozen=True)
class Appointment:
    tick: int
    site: int

    @property
    def aperture(self):
        return self.site-self.tick

    def receive(self, pads=0):
        if self.site < 164 or pads < 0:
            raise ValueError("expected site >=164 and nonnegative padding")
        return self.tick+period(pads)*(self.site-164)


def track(payload, tape, rank, slot):
    """Track timing envelope and producing rule, not a full spatial replay.

    The true tap fixes one offset in the interval. We don't assume either
    endpoint is the tap. The appendant lookup uses prior commands only.
    """
    start = len(encode(tape))
    if rank < start:
        raise ValueError("expected a generated rank")
    rules = latch(payload).rules
    source = None
    for c in visits(payload, tape, rank+1):
        if c.command == rank:
            if source is None or source[-1] != c.head:
                raise AssertionError("wrong appendant")
            r = Window(c).copy(slot)
            return source, Appointment(r.tick, r.west), Appointment(r.tick, r.east)
        if c.head == "1":
            app = rules[c.command % 8]
            if start <= rank < start+len(app):
                source = c.command, rank-start, app[rank-start]
            start += len(app)
    raise ValueError("empty source before the chosen rank")


def mount(p: Plan, west: str):
    """Finite-cut Post.mount. The last target cells are always 0110."""
    t = p.tick+1
    if t <= 0 or not p.armed:
        raise ValueError("positive tick and an enabled command required")
    at = Appointment(t, t-p.rank)
    z = int(bits(_pair(_date(p.start, p.command)), p.rank+1), 2)
    prefix = _west(z, t, west+"0110")
    return at, Row(prefix+bits(z, p.rank+1), at.aperture-len(prefix))


@dataclass(frozen=True)
class Trace:
    mode: str
    earlier: str
    launch: str
    receipt: str
    landing: int
    hits: tuple


def replay(tape, rank, *, flip=False, backend="auto"):
    """Sample the whole flight and two groups of 16 fixed-site probes.

    The optional single edit occurs after the launch window is sampled.
    """
    p = schedule(tape, RULES, rank)
    extent = len(tape)
    for j, (_, _, bit) in enumerate(p.prior):
        if j >= extent:
            raise ValueError("exhausted program")
        if bit:
            extent += len(RULES[j % len(RULES)])
    if p.tick+1-p.rank != 165 or not len(tape) <= rank < extent:
        raise ValueError("demo requires a generated one-hop contact")
    at, row = mount(p, prepare(1, 0, backend))
    receive = at.receive()
    landing = receive+482
    dates = (landing+36181, landing+36181+68144)
    probes = tuple(range(7))+PINS
    windows = [(t, j, 1) for t, j, _ in p.prior]
    windows += [(at.tick, 161, 5), (receive, 160, 5),
                (landing, 0, max(WIDTHS[4], WIDTHS[10]))]
    windows += [(d+j, SITE, 1) for d in dates for j in probes]
    mode, values = sample(row, windows, backend, flip=(at.tick, at.site) if flip else None)
    earlier = "".join(values[:rank])
    launch, receipt, entered = values[rank:rank+3]
    raw = "".join(values[rank+3:])
    hits = tuple(d for i, d in enumerate(dates) if raw[16*i:16*i+16] == MARK+"1"*9)
    if earlier != "".join(str(b) for _, _, b in p.prior):
        raise AssertionError("earlier command changed")
    b = int(launch[-1]) ^ int(flip)
    label = 4 if b else 10
    if launch[:4] != "0110" or receipt != "0110"+str(b):
        raise AssertionError("bad flight")
    if not entered.startswith(word(PHASES[label], WIDTHS[label])):
        raise AssertionError("wrong gate label")
    if hits != (dates if b else ()):
        raise AssertionError("unexpected marker")
    return Trace(mode, earlier, launch, receipt, landing, hits)


if __name__ == "__main__":
    for tape, rank in CASES:
        for flip in (False, True):
            print(tape, rank, "edited" if flip else "natural", replay(tape, rank, flip=flip))
    source, lo, hi = track("010", "0", 20, 0)
    print("symbolic Track rank 20 written at", source, "selected date bits", lo.tick.bit_length())
    print("possible receipt bit lengths", lo.receive().bit_length(), hi.receive().bit_length())
