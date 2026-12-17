"""Two guarded Rule 30 transfers and two successive addressed writes.

The small examples step between all visits. At long distances the
period and first-difference sites are unknown numerically. Those runs
test the local transfer and a schedule for a specified return mode.
"""
from argparse import ArgumentParser
from bisect import bisect_left
from collections import defaultdict
from dataclasses import dataclass
from functools import lru_cache
from itertools import product

from research.forward.balance.forward_balance import remap, twice
from research.forward.broadcast.forward_broadcast import FIRST, arrival, initial, message, packet, routes, stream, validate
from research.forward.reach.forward_reach import toggle
from research.general.orbits.orbits import EXE, sample
from research.general.ring_scan.ring_scan import bits, direct, text
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Schedule:
    load: int
    first: int
    second: int
    close: int
    before: int
    after: int
    sign_a: int
    sign_b: int
    left: int
    right: int
    flip: int
    swap: int

    def mix(self, mode):
        return 1 ^ twice(mode) ^ self.flip

    def choices(self, mode, data):
        a, b = data[:2]
        return a ^ self.left, b ^ (self.mix(mode) & a) ^ self.right

    def request(self, mode, first, second):
        a = first ^ self.left
        return a, second ^ (self.mix(mode) & a) ^ self.right


def arrivals(code):
    """The odd and even tracks are 29 and 400 rays behind the front."""
    return (201, 16) if code >= 16 else (16, 202)


def recover(trace, times, mode, contact=0):
    """Search parallel truth tables for one program.

    The two masks at the arrival times are the only commands.
    Try signed copies at a common load. Both commands must still be
    present after the first write. Test the second write, return to the
    load, and a separate D/E write selected by C.
    """
    mask = 65535
    rows = [tuple(v & mask for v in w[:4]) for w in trace]
    a, b = rows[times[0]][0], rows[times[1]][1]
    triples, pair, payload = (defaultdict(list) for _ in range(3))
    for t, row in enumerate(rows):
        triples[row[:3]].append(t)
        pair[row[:2]].append(t)
        payload[row[2:]].append(t)
    paths = routes(trace)
    mu = twice(mode)

    def returned(v):
        return remap(mode, v & 255)*257

    flip = int(returned(b) != b)
    mix = 1 ^ mu ^ flip

    def options():
        for sa, sb in product(range(2), repeat=2):
            cmd = a ^ mask*sa, b ^ mask*sb
            for load in pair[cmd]:
                if load < 202:
                    continue
                _, _, c, d = rows[load]
                route = next((r for r in paths[c*65537] if r[0] > load), None)
                if route is None:
                    continue
                target = returned(c)
                if not mu and not (c ^ target) >> contact & 1:
                    continue
                ends = triples[cmd[0] ^ mask, returned(cmd[1]), target]
                for f, g in product(range(2), repeat=2):
                    one, two = a ^ mask*f, b ^ a*mix ^ mask*g
                    if c ^ one ^ two != target:
                        continue
                    left, right = sa ^ f, sb ^ sa*mix ^ g
                    for first in payload[c ^ one, d ^ one ^ mask]:
                        if first <= load or rows[first][:2] != cmd:
                            continue
                        for second in payload[target, d ^ one ^ two]:
                            if second <= first:
                                continue
                            i = bisect_left(ends, second)
                            if i == len(ends):
                                continue
                            close = ends[i]
                            io = sa + 2*sb
                            priority = (1-left, 1-right, int(rows[second][:2] == cmd),
                                        int(io == 0), -close, io, load, first, second, f, g)
                            yield priority, Schedule(load, first, second, close, *route[:2],
                                                     sa, sb, left, right, flip, route[2])

    return max(options(), key=lambda item: item[0])[1]


@lru_cache(32)
def plans(code):
    if not 0 <= code < 32:
        raise ValueError("Expected an arrival class from 0 through 31")
    site = next(j for j in range(FIRST, FIRST+32) if arrival(j, 0) == code)
    driver = direct(packet((0,)*5), site, (site-470)//2)
    trace = list(stream(driver, site, 2129))
    return tuple(recover(trace, arrivals(code), m) for m in range(16))


@dataclass(frozen=True)
class Station:
    site: int
    mode: int
    contact: int
    arrivals: tuple
    plan: Schedule
    period: int = 0

    @property
    def times(self):
        p = self.plan
        return tuple(self.contact+t for t in self.arrivals+(
            p.load, p.first, p.second, p.close, p.before, p.after))

    def cells(self, x):
        return bits(x >> self.site, 5)

    def install(self, x, values):
        validate(values)
        for j, v in enumerate(values, self.site):
            x ^= ((direct(x, j+1, self.times[2]) >> j) ^ v) << j
        return x


@dataclass(frozen=True)
class Link:
    data: tuple
    sender: Station
    receiver: Station
    signs: tuple

    def install(self, values=None):
        x = initial(self.data)
        return x if values is None else self.receiver.install(x, values)

    def departure(self, index):
        i = index ^ ((self.receiver.site-self.sender.site) % 2)
        return self.sender.times[i], self.sender.site+i


def short(which=0):
    if which == 0:
        s = Station(65, 14, 26, (44, 22), Schedule(286, 616, 1180, 1412, 540, 1256,
                                                  1, 1, 0, 0, 0, 1), 4096)
        b = Station(71, 14, 26, (47, 25), Schedule(654, 884, 908, 958, 693, 1093,
                                                  0, 0, 0, 0, 0, 1), 32768)
        return Link(bits(8, 5), s, b, (0, 1))
    if which == 1:
        s = Station(65, 14, 26, (138, 141), Schedule(214, 722, 1444, 1580, 540, 1256,
                                                    1, 0, 0, 0, 1, 0), 4096)
        b = Station(73, 8, 26, (142, 145), Schedule(607, 967, 1309, 1483, 698, 1278,
                                                   1, 0, 0, 0, 0, 1), 32768)
        return Link(bits(2, 5), s, b, (1, 0))
    raise ValueError("Use example 0 or 1")


def far(data, gap=65, mode=0, extra=0):
    validate(data)
    if gap < 2 or extra < 0 or not 0 <= mode < 16:
        raise ValueError("Expected gap ≥2, extra ≥0 and a four-bit mode")
    q = message(data)

    def station(j):
        code = arrival(j, q)
        return Station(j, mode, 26+(j-470)//2, arrivals(code), plans(code)[mode])

    s, b = (station(FIRST+extra+h) for h in (0, gap))
    start = 26+5376+8*q
    signs = []
    for i in (0, 1):
        pattern = "1101001011010010" if (b.site+i) % 2 else "0000011011111001"
        t = s.times[i ^ (gap % 2)]-start
        u = b.times[i]-1-start
        signs.append(int(pattern[t % 16]) ^ int(pattern[u % 16]))
    return Link(data, s, b, tuple(signs))


@dataclass(frozen=True)
class Visit:
    a: int
    b: int
    load: tuple
    first: tuple
    second: tuple
    close: tuple
    before: tuple
    after: tuple

    @property
    def choice(self):
        return self.before[3] ^ self.after[3]

    def verify(self, s, previous=None):
        p = s.plan
        a, b, c = self.load[:3]
        one, two = p.choices(s.mode, self.load)
        if ((a, b) != (self.a ^ p.sign_a, self.b ^ p.sign_b)
                or self.first[:2] != (a, b)
                or self.first[2:4] != toggle(self.load[2:4], one)
                or self.second[2:4] != toggle(self.first[2:4], two)
                or self.close[:3] != (1-a, b ^ p.flip, self.second[2])
                or self.after[3:] != toggle(self.before[3:], c ^ p.swap)
                or (previous and previous.close[:3] != self.load[:3])):
            raise AssertionError(("receiver", s, self, previous))


@dataclass(frozen=True)
class Delivery:
    sent: int
    incoming: int
    guard: int
    old: int
    received: int
    comparison: int

    def verify(self, sign):
        if (self.incoming != self.sent ^ sign
                or self.received != self.old ^ (self.guard | self.incoming)
                or self.comparison != self.old ^ (self.guard | (1-self.incoming))):
            raise AssertionError(("relay", self, sign))


def snapshots(x, width, events):
    by_time = {}
    now = 0
    for t in sorted(set(events)):
        x = direct(x, width, t-now)
        by_time[t] = x
        now = t
    return by_time


def read(history, station):
    a, b, *samples = (station.cells(history[t]) for t in station.times)
    return Visit(a[0], b[1], *samples)


def passage(x, link):
    """Exact uninterrupted ticks plus two separate one-cell comparisons."""
    s, b = link.sender, link.receiver
    events = s.times+b.times+tuple(t-1 for t in b.times[:2])
    history = snapshots(x, b.site+5, events)
    deliveries = []
    for i, t in enumerate(b.times[:2]):
        u, j = link.departure(i)
        end = b.site+i
        if j+2*(t-u) != end:
            raise AssertionError("Misaligned endpoints")
        sent = (history[u] >> j) & 1
        incoming, guard, old = bits(history[t-1] >> (end-2), 3)
        received = history[t] >> end & 1
        changed = direct(history[u] ^ (1 << j), end+1, t-u) >> end
        delivery = Delivery(sent, incoming, guard, old, received, changed)
        delivery.verify(link.signs[i])
        deliveries.append(delivery)
    before, after = read(history, s), read(history, b)
    before.verify(s)
    after.verify(b)
    if deliveries[0].guard:
        raise AssertionError("Unexpected closed first track")
    return before, after, tuple(deliveries)


def visits(link, values=None, count=5):
    """Step through the entire gap. Include every intervening sender visit."""
    if count <= 0 or (count > 1 and not link.receiver.period):
        raise ValueError("Long cases support a single passage")
    s, b = link.sender, link.receiver
    x = link.install(values)
    senders, receivers, gates = [], [], []
    for k in range(count):
        early, late, deliveries = passage(x, link)
        late.verify(b, receivers[-1] if k else None)
        early.verify(s, senders[-1] if k else None)
        receivers.append(late)
        senders.append(early)
        gates.append(deliveries[1].guard)
        if k and gates[k] == gates[k-1]:
            raise AssertionError("B gate did not change")
        if k+1 < count:
            for _ in range(1, b.period//s.period):
                x = direct(x, b.site+5, s.period)
                f = read(snapshots(x, s.site+5, s.times), s)
                f.verify(s, senders[-1])
                senders.append(f)
            x = direct(x, b.site+5, s.period)
    return tuple(senders), tuple(receivers), tuple(gates)


def check_native(x, link):
    """Compare ordinary ticks and each isolated edit with orbit_fast."""
    if not EXE.is_file():
        raise RuntimeError("Build orbit_fast first")
    row = Row(bin(x)[2:], 1-x.bit_length())
    s, b = link.sender, link.receiver
    early, late, deliveries = passage(x, link)

    def window(events, edit=None):
        flip = (edit[0], edit[0]-edit[1]) if edit else None
        order = sorted(set(events))
        name, raw = sample(row, [(t, t-j-4, 5) for t, j in order], flip=flip)
        lookup = dict(zip(order, raw))
        return name, [bits(int(lookup[key], 2), 5) for key in events]

    for station, result in ((s, early), (b, late)):
        name, (a, v, *data) = window([(t, station.site) for t in station.times])
        if Visit(a[0], v[1], *data) != result:
            raise AssertionError("Physical readout mismatch")
    for i, item in enumerate(deliveries):
        t = b.times[i]
        end = b.site+i
        _, (prior,) = window([(t-1, end-2)])
        _, (edit,) = window([(t, end)], link.departure(i))
        if prior[:3] != (item.incoming, item.guard, item.old) or edit[0] != item.comparison:
            raise AssertionError("Physical comparison mismatch")
    return name


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--short", type=int, choices=(0, 1), default=0)
    parser.add_argument("--gap", type=int, help="long passage with this many rays between station starts")
    parser.add_argument("--mode", type=int, choices=range(16), default=0)
    parser.add_argument("--visits", type=int, default=5)
    parser.add_argument("--data", help="set all five ABCDE load bits")
    parser.add_argument("--native", action="store_true")
    args = parser.parse_args()
    if args.visits < 1 or (args.gap is not None and args.gap < 2):
        parser.error("Use a positive count and a gap of at least two")
    if args.data is not None and (len(args.data) != 5 or set(args.data)-{"0", "1"}):
        parser.error("Set ABCDE as five literal bits")
    values = tuple(map(int, args.data)) if args.data is not None else None
    link = short(args.short)
    if args.gap is not None:
        link = far(link.data, args.gap, args.mode)
        print("One long passage for a specified mode")
    s, b = link.sender, link.receiver
    early, late, gates = visits(link, values, args.visits if b.period else 1)
    print(f"Rays {s.site} to {b.site}, {len(early)} sender visits")
    print("visit  B gate   load   first  second   DE")
    for k, (v, gate) in enumerate(zip(late, gates)):
        print(f"{k:5}  {('open', 'closed')[gate]:6}   {text(v.load[:4])}   "
              f"{text(v.first[:4])}   {text(v.second[:4])}   {'ED'[v.choice]}")
    if args.native:
        print(check_native(link.install(values), link))


if __name__ == "__main__":
    main()
