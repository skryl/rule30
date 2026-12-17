"""Bell on one clock. The probes, column and timing walker read one orbit.

The simulation takes one step per ordinary Rule 30 tick. A fresh scout
can leave the source at each strobe. The main pair can restart from
the source after the timing walker returns. Both operations and the
controller are external. No operation changes the cells.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass.ring import compass_ring as ring
from research.compass_bell.overview.compass_bell import Target, encode_program, launch
from research.compass_bell.duet.compass_bell_duet import cadence, extra, scale
from research.compass_bell.trio.compass_bell_trio import decode, wait
from research.forward.scout.forward_scout import Lane, Probe, PAIRS
from research.general.rule30.rule30 import Program
from research.watch_head.pilot.watch_head_pilot import BASE, P


@dataclass(frozen=True)
class Column:
    start: int
    lag: int
    scan: bool
    slot: int
    tick: int
    bits: str

    @property
    def site(self):
        return self.tick+9


@dataclass(frozen=True)
class Pulse:
    bit: str
    start: int
    end: int
    home: int


class Strip:
    """The replay environment supplies current pair and single-cell reads."""

    p = P
    bottom = -106

    def __init__(self, origin):
        self.install = P*origin+1
        self.tick = P
        self.bits = ring.move(ring.raw(BASE, -self.bottom), -self.bottom,
                              self.install+self.tick)
        self.samples = {}
        self.contacts = []

    def advance(self):
        # Rays -106 through 149. Repeat rays 7 and 8 just above the strip.
        x = self.bits
        full = x | ((x >> 113 & 3) << 256)
        self.bits = (x ^ (full >> 1 | full >> 2)) & ((1 << 256)-1)
        self.tick += 1

    def _cover(self, ray):
        raise ValueError("replay exceeds finite strip")

    def append(self, sample):
        # The scout log in forward_scout.Lane uses physical sites.
        t, site, bits = sample
        self.samples[self.install+t, site-t, len(bits)] = bits

    def bit(self, ray):
        bit = str(self.bits >> (ray-self.bottom) & 1)
        self.append((self.tick, self.tick+ray, bit))
        return bit


class BellProbe(Probe):
    def move(self, pair):
        if self.side is None:
            if pair == 2:
                self.lane.left()
                return True
            self.side = pair == 3
        self.phase = (self.phase+1) % (13*P)
        return False

    def read(self):
        lane = self.lane
        pair = lane.read()
        t = lane.strip.tick
        lane.strip.append((t, t+lane.ray, PAIRS[pair]))
        return pair


class Receiver:
    """Only the physical sensors, the timing walker's zero test and
    finite state choose the next move. Dates and distances go to logs.
    """

    def __init__(self, p, z, strip):
        self.p, self.z = p, z
        self.period = 2*p.size
        self.rate = 128*scale(z)
        self.align = extra(z)+1
        self.probe = BellProbe(Lane(strip, strip))
        self.strip = strip
        self.x = self.rem = self.lag = 0
        self.head = 0
        self.pending = ""
        self.visits, self.scans, self.pulses = [], [], []
        self.begin()

    def begin(self):
        self.fresh = None
        self.slot = self.head
        self.mode = "scan" if self.pending else "read"
        self.open_column()

    def open_column(self):
        self.remaining = wait(self.slot, self.lag)+1
        self.triple = ""
        self.start, self.depth = self.strip.tick, self.probe.h  # log only

    def sample(self, limit):
        if self.remaining is None:
            return False
        if self.remaining:
            self.remaining -= 1
            return False
        self.triple += self.strip.bit(9-len(self.triple))
        if len(self.triple) < 3:
            return False
        self.remaining = None
        event = Column(self.start, self.depth, self.mode == "scan", self.slot,
                       self.strip.tick-2, self.triple)
        bit, _ = decode(self.triple)
        if self.mode == "read":
            self.visits.append(event)
            self.bit = bit
            return bit is None or len(self.visits) == limit
        self.scans.append(event)
        if self.fresh is None:
            self.fresh = bit is None
        if bit is None:
            self.mode = "align"
            self.count = self.align
            self.debit = cadence(self.p, self.z, self.slot, self.fresh, self.pending[0])[0]
        return False

    def contact(self, residue):
        if self.remaining is not None:
            raise AssertionError("new contact before column available")
        self.strip.contacts.append((self.strip.tick, self.probe.h, residue))
        self.probe.arm()
        if self.mode == "pulse":
            self.end = self.strip.tick
            self.mode = "return"
        elif self.mode == "align":
            self.count -= 1
            if not self.count:
                self.mode = "pulse"
                self.pulse = self.strip.tick
        elif residue in (1, 12):
            if self.mode == "scan":
                self.slot = (self.slot+1) % self.period
                self.open_column()
            else:
                if self.bit == "1":
                    self.pending = self.p.program.rules[self.head % self.p.size]
                self.head = (self.head+1) % self.period
                self.begin()

    def restart(self):
        self.pulses.append(Pulse(self.pending[0], self.pulse, self.end, self.strip.tick))
        self.pending = self.pending[1:]
        self.probe.lane.ray = -3
        self.lag = 0
        self.begin()

    def walk(self, west):
        if west:
            self.lag = (self.lag+1) % 26
            speed = self.rate
        elif self.mode == "read":
            speed = 0
        elif self.mode == "pulse":
            speed = self.rate-self.debit
        else:
            speed = self.rate
        dx, self.rem = divmod(self.rem+speed, 64*self.rate)
        if abs(dx) > 1:
            raise AssertionError("walker exceeded one cell per tick")
        self.x += dx

    def run(self, limit, budget):
        while self.strip.tick <= budget:
            if self.mode == "return" and self.x == self.rem == 0:
                self.restart()
            if self.mode != "return":
                phase = self.probe.signal(None)
                if phase is not None:
                    self.contact(phase)
            if self.sample(limit):
                return self
            west = False
            if self.mode != "return":
                raw = self.probe.read() if self.probe.side is None else None
                west = self.probe.move(raw)
            self.walk(west)
            self.strip.advance()
        raise ValueError("finite replay budget exhausted")


def observe(p, word, limit=3, z=0, budget=4000000):
    """Limit and budget apply only to this finite experiment."""
    if limit < 1 or z < 0 or budget < P:
        raise ValueError("expected a nonnegative payload and positive bounds")
    origin = launch(p, z, 0, word)
    if P*origin+1 > budget:
        raise ValueError("installation exceeds replay budget")
    return Receiver(p, z, Strip(origin)).run(limit, budget)


def verify(run, backend="auto"):
    """Check the raw probes and every bit of every column from the master seed."""
    return ring.verify(BASE, run.strip.samples, -run.strip.bottom, backend)


def validate(p, word, run):
    """Independent dates, head values and marks from the source, after replay."""
    z = run.z
    initial = launch(p, z, 0, word)
    age, lag = initial+1, 0
    visits, scans = iter(run.visits), iter(run.scans)
    pulses, contacts = iter(run.pulses), iter(run.strip.contacts)

    def time():
        return P*(age-initial)+lag

    def record():
        nonlocal age, lag
        gap = age & -age
        age += gap
        lag = (ring.distance(gap.bit_length()-1)-2)//2
        expected = time(), lag, gap % 13
        if next(contacts, None) != expected:
            raise AssertionError(("contact", expected))
        return gap % 13

    def read(j, w, scan):
        if age != launch(p, z, j, w)+(1 << (6*j)):
            raise AssertionError(("age", age, j, w))
        col = next(scans if scan else visits)
        when = time()+1+wait(j, lag)
        bit = w[0] if w else None
        if decode(col.bits) != (bit, bool(w) and p.armed(j)):
            raise AssertionError(("status", col, j, w))
        if col != Column(time(), lag, scan, j % (2*p.size), when, col.bits):
            raise AssertionError(("date", col, time(), lag))
        if w and (scan or j+1 < len(run.visits)):
            while record() not in (1, 12):
                pass

    for j, (slot, w) in enumerate(p.program.states(word, len(run.visits)-1)):
        read(j, w, False)
        if not w or j+1 == len(run.visits):
            break
        output = p.program.rules[slot] if w[0] == "1" else ""
        w = w[1:]
        for bit in output:
            for k in range(len(w)+1):
                read(j+1+k, w[k:], True)
            for _ in range(1+extra(z)):
                record()
            if age != 2*scale(z) << (6*(j+1+len(w))):
                raise AssertionError(("alignment", age))
            begin = time()
            record()
            end = time()
            w += bit
            age, lag = launch(p, z, j+1, w)+(1 << (6*(j+1))), 0
            pulse = Pulse(bit, begin, end, time())
            if end >= time() or next(pulses) != pulse:
                raise AssertionError(("payment", pulse))
    if any(next(it, None) is not None for it in (visits, scans, pulses, contacts)):
        raise AssertionError("extra action")


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--rules", default="1,,,")
    cli.add_argument("--mark", type=int, default=1)
    cli.add_argument("--word", default="1")
    cli.add_argument("--events", type=int, default=3)
    cli.add_argument("--payload", type=int, default=0)
    cli.add_argument("--packed", action="store_true")
    cli.add_argument("--budget", type=int, default=4000000)
    cli.add_argument("--verify", action="store_true")
    cli.add_argument("--backend", choices=("auto", "avx2", "avx512", "scalar", "python"),
                     default="auto")
    args = cli.parse_args()
    p = Target(Program(tuple(args.rules.split(","))), args.mark)
    z = encode_program(p) if args.packed else args.payload
    run = observe(p, args.word, args.events, z, args.budget)
    validate(p, args.word, run)
    for event in sorted(run.visits+run.scans, key=lambda e: e.tick):
        print(event, "site", event.site)
    print("timing pulses", run.pulses)
    print("contacts", len(run.strip.contacts), "windows", len(run.strip.samples))
    if args.verify:
        print("direct replay", verify(run, args.backend))


if __name__ == "__main__":
    main()
