"""Three high cells. No external coordinate origin.

Locate the endpoints by fixed windows. The color reference and
the input trigger are samples of the same ordinary Rule 30 field.
The passive comparison and the command controller remain external.
"""
from research.compass_queue.overview.compass_queue import body
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row
from research.queue_dial.kite.queue_dial_kite import Visit
from research.queue_dial.sieve.queue_dial_sieve import Chain, Controller
from research.queue_dial.tint.queue_dial_tint import rotate


def seed(w, offset=0):
    return Row("1"+"0"*body(w)+"11", offset)


def locate(row):
    hi = [row.start+i for i, b in enumerate(row.data) if b == "1"]
    left = [i for i in hi if not row[i-1] and (not row[i+1] or row[i+2])]
    right = [i for i in hi if row[i-1] and not row[i+1]]
    if len(left) != 1 or len(right) != 1:
        raise ValueError("expected unique endpoints")
    return left[0], right[0]


class Relay:
    """Each right-side slot advances two ray indices per tick."""

    def __init__(self):
        self.mask = self.base = self.seen = self.past = self.high = 0
        self.one = self.two = 0

    def advance(self, bits, tick):
        # The age-zero comparison sends its pair of bits east.
        # In these moving coordinates that leaves the pair in place.
        self.base |= bits & (3 << (2*tick))
        self.mask = (self.mask << 2) | 1
        diff = bits ^ self.base
        seen = self.seen << 2
        r = diff & self.mask & ~seen
        l = (diff >> 1) & self.mask & ~(seen | r)
        self.seen = seen | r | l
        a, b = self.one << 2, self.two << 2
        c, d = rotate(a, b, self.past & self.mask)
        self.one, self.two = rotate(c, d, (self.past >> 1) & self.mask)
        self.high = (self.high << 2) | (r & ~(a | b)) | (l & ~(c | d))
        self.past |= r | (l << 1)

    def packet(self, index):
        if (self.seen >> index) & 1:
            return (self.high >> index) & 1


class Startup:
    """The first raw one triggers a chase. A second chase follows."""

    def __init__(self, anchor, right):
        self.home = anchor
        self.pos = right-2
        self.stage = "probe"
        self.crossing = None
        self.delay = 0

    def advance(self, bits, right_edge, tick, scout):
        if self.stage == "probe":
            if (bits >> (right_edge-self.pos)) & 1:
                self.crossing = tick, self.pos
                self.stage = "first"
            else:
                self.pos -= 1
                return False
        elif self.stage in ("first", "second"):
            self.pos -= 1
        elif self.stage in ("back", "signal"):
            self.pos += 1
        elif self.stage == "delay":
            self.delay -= 1
            if self.delay == 0:
                self.stage = "second"
        if self.pos == scout:
            if self.stage == "first":
                self.stage = "back"
            elif self.stage == "second":
                self.stage = "signal"
        if self.pos == self.home:
            if self.stage == "back":
                self.stage = "delay"
                self.delay = 2
            elif self.stage == "signal":
                self.stage = "done"
                return True
        return False


class Network:
    def __init__(self, row):
        self.home, self.right = locate(row)
        self.scout = self.home
        self.marker = Startup(self.home, self.right)
        self.relay = Relay()
        self.east = [0, 0]

    def advance(self, bits, tick):
        edge = self.right+tick
        self.relay.advance(bits, tick)
        self.east = [x >> 1 for x in self.east]
        if tick % 2:
            self.scout -= 1
        else:
            packet = self.relay.packet(edge-self.scout)
            if packet is not None:
                self.east[packet] |= 1 << (self.home-self.scout)
        start = self.marker.advance(bits, edge, tick, self.scout)
        c = next((i for i, lane in enumerate(self.east) if lane & 1), None)
        return c, start


def observe(row, program, horizon, stride=1):
    if horizon < 0 or stride < 1:
        raise ValueError("expected a nonnegative horizon and positive stride")
    network = Network(row)
    bits = int(row.data, 2)
    chain, controller = Chain(), Controller(program)
    visits, rows = [], {}
    for tick in range(horizon+1):
        if tick:
            bits ^= (bits << 1) | (bits << 2)
        if tick % stride == 0:
            rows[tick] = bits
        bit, marker = network.advance(bits, tick)
        chain.advance(bit)
        answer = controller.advance(chain, marker)
        if answer is not None:
            visits.append(Visit(tick, answer))
            if answer == "halt":
                break
    rows[tick] = bits
    windows = [(t, row.start-t, 2*t+len(row.data)) for t in rows]
    return network.home, network.marker.crossing, visits, windows, list(rows.values())


def replay(program, w, horizon, offset=0, backend="auto", stride=1):
    row = seed(w, offset)
    home, trigger, visits, windows, rows = observe(row, program, horizon, stride)
    mode, raw = sample(row, windows, backend)
    if [int(v, 2) for v in raw] != rows:
        raise AssertionError("native and packed fields disagree")
    first = body(w)//2
    crossing = (first, offset+first) if first <= horizon else None
    if (home, trigger) != (offset, crossing):
        raise AssertionError("physical crossing disagrees")
    expected = []
    for n, (_, v) in enumerate(program.states(w, len(visits))):
        age = 8**n*(body(v)+2)
        delay = 6*8**n*(10-2*int(v[0])) if v else 6*n
        tick = 3*(body(w)+2)+6*age+delay
        if tick > horizon:
            break
        expected.append(Visit(tick, v[:1] or "halt"))
    if visits != expected:
        raise AssertionError((visits, expected))
    return mode, home, trigger, visits, len(rows)


if __name__ == "__main__":
    for rules, w, horizon, stride in [(("",), "", 20, 1), (("0",), "1", 830, 1),
                                     (("01", "", ""), "1", 6200, 61),
                                     (("10", "", ""), "1", 6200, 61)]:
        print(rules, w, replay(Program(rules), w, horizon, offset=-37, stride=stride))
