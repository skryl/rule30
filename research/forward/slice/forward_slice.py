"""Read the unchanged Queue through a single physical path or a stationary site.

The path scanner compares at most three samples in a block before choosing
the next block duration. The controller uses unbounded integer clocks.
Independent checks follow the original physical launches and source steps.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import encode, header, launch
from research.compass.tally.compass_tally import evolve, period
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program


@dataclass(frozen=True)
class Reading:
    phase: int
    depths: tuple[int, int]
    pair: tuple[int, int]
    value: int | None
    switch: bool
    end: int

    def hit(self, mark):
        if mark is None:
            return self.value is None
        return self.phase == mark and self.value == 1


def decode(a, b):
    return 1 if not a else (None if b else 0)


class Walk:
    """A raw detector path. Frame evolution generates its literal samples."""

    def __init__(self, row, edge, depth, geometric=False):
        if depth < edge or row.right != "0" or row.start+len(row.data) > edge+1:
            raise ValueError("Need a blank exterior and a complete header")
        self.edge = edge
        self.depth = depth
        self.geometric = geometric
        self.bits = int(cone(row, edge-depth, edge+1)[::-1], 2)
        self.tick = self.end = 0
        self.log = []

    def block(self, k, width, phases):
        if self.geometric:
            start = width = 2 << k
        else:
            start = self.end
        self.end = start+width
        dates = [start+(t-start) % width for t in phases]
        raw = {}
        for t in sorted(set(dates)):
            if t < self.tick:
                raise AssertionError("Path moved backwards")
            self.bits = evolve(self.bits, t-self.tick)
            self.tick = t
            raw[t] = self.bits >> (self.depth-k) & 1
            self.log.append((t, self.edge-k+t, raw[t]))
        return tuple(raw[t] for t in dates)


class Station:
    """Two preceding temporal lanes seed an XOR scan at each new depth."""

    def __init__(self, edge, column, payload=None):
        if edge < 1 or not column or any(bit not in (0, 1) for bit in column):
            raise ValueError("Missing header or invalid column")
        self.edge = edge
        self.column = column
        self.end = self.u = self.v = 0
        self.width = 1
        self.log = []
        self.profile = None
        if payload is not None:
            if len(payload)+1 != edge:
                raise ValueError("Wrong program length")
            self.profile = evolve(int(("1"+payload+"1")[::-1], 2), 1)

    def anchor(self, k):
        if self.profile is not None and k < self.edge:
            return 0, self.profile >> (self.edge-k) & 1
        tick = k if self.profile is None else k-self.edge
        bit = self.column[tick]
        self.end = tick+1
        self.log.append((tick, self.edge if self.profile is None else 0, bit))
        return tick, bit

    def block(self, k, width, phases):
        when, value = self.anchor(k)
        while self.width < width:
            self.u |= self.u << self.width
            self.v |= self.v << self.width
            self.width *= 2
        if self.width != width:
            raise AssertionError("Durations must grow by powers of two")
        mask = (1 << width)-1
        lane = (self.u | self.v) << 1 & mask
        stride = 1
        while stride < width:
            lane ^= (lane << stride) & mask
            stride *= 2
        if lane >> (when % width) & 1 != value:
            lane ^= mask
        self.u, self.v = lane, self.u
        return tuple(lane >> (t % width) & 1 for t in phases)


def scan(reader, size, d, depth):
    """Consume each depth in order. No input word, tap positions or signs."""
    if size < 1 or d < 1 or d % size or depth < d+1:
        raise ValueError("Need a complete positive rectangular header")
    p = period(d)*16
    payload = []
    for k in range(d+1):
        bits = reader.block(k, p, (2*period(d)-1,) if k else ())
        payload.extend(bits)
    data = "".join(map(str, reversed(payload)))
    slot = d//size
    table = [2*int(data[i:i+slot][::-1], 2) for i in range(0, d, slot)]
    elapsed = head = bound = reserve = 0
    half = None
    for k in range(d+1, depth+1):
        scale = 1 << head
        u = scale if half is None else 3*scale
        interval = 2*scale if half is None else 4*scale
        candidate = elapsed if reserve is None else elapsed+(reserve << head)
        phases = (p*(elapsed+u), p*(elapsed+u+interval), p*(candidate+u))
        x, twin, y = reader.block(k, 2*p*interval, phases)
        if x == twin:
            continue
        if half is None:
            half = (x, y, k)
            continue
        a, b, i = half
        switch = reserve is not None and decode(a, x) is None
        if switch:
            elapsed = candidate
            bound += head
            reserve = None
        pair = (b, y) if switch else (a, x)
        phase = head//3 % size
        value = decode(*pair)
        yield Reading(phase, (i, k), pair, value, switch, reader.end)
        if value is None:
            return
        elapsed += scale if value else 3*scale
        if value:
            offset = table[phase] << bound
            if reserve is None:
                elapsed += offset
            else:
                reserve += offset
            bound += 3*(table[phase].bit_length()//3)
        head += 3
        half = None


def observe(row, size, d, depth, path="paced", backend="auto", profile=None):
    """Only the site-zero variant uses a known finite program profile."""
    if depth < d+1:
        raise ValueError("Choose a depth including the header")
    edge = d+1
    if path in ("paced", "geometric"):
        reader = Walk(row, edge, depth, path == "geometric")
    elif path in ("edge", "zero"):
        if path == "zero" and profile is None:
            raise ValueError("Site zero needs the fixed program profile")
        site = 0 if path == "zero" else edge
        last = depth+site-edge
        _, raw = sample(row, ((t, site, 1) for t in range(last+1)), backend)
        reader = Station(edge, tuple(map(int, raw)), profile if path == "zero" else None)
    else:
        raise ValueError("Unknown measurement path")
    return reader, list(scan(reader, size, d, depth))


def verify(row, program, word, reader, events, backend="auto"):
    """Check both raw visits and their active pop counterparts independently."""
    d = len(header(program))
    p = 16*period(d)
    queries = list(reader.log)
    states = program.states(word, len(events))
    for n, record in enumerate(events):
        phase, tape = next(states)
        bit = int(tape[0]) if tape else None
        if (phase, bit, n == len(word)) != (record.phase, record.value, record.switch):
            raise AssertionError(("source", n, record, tape))
        j = 3*n
        elapsed = launch(j, tape)-launch(0, word)
        for k, value, pause in zip(record.depths, record.pair, (1, 3)):
            t = p*(elapsed+(pause << j))
            queries.append((t, d+1-k+t, value))
    queries.sort()
    used, out = sample(row, ((t, i, 1) for t, i, _ in queries), backend)
    for query, value in zip(queries, out, strict=True):
        if query[2] != int(value):
            raise AssertionError(("physical replay", query, value))
    return used


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="1,0")
    parser.add_argument("--word", default="1")
    parser.add_argument("--path", choices=("paced", "geometric", "edge", "zero"), default="paced")
    parser.add_argument("--depth", type=int, help="Last depth for the finite replay")
    parser.add_argument("--mark", type=int)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"),
                        default="auto")
    args = parser.parse_args()
    program = Program(tuple(args.rules.split(",")))
    d = len(header(program))
    if args.mark is not None and not 0 <= args.mark < len(program.rules):
        parser.error("Mark outside program")
    depth = args.depth if args.depth is not None else (20 if args.path == "geometric" else 48)
    row = encode(program, args.word, args.backend)
    reader, events = observe(row, len(program.rules), d, depth, args.path, args.backend,
                             header(program) if args.path == "zero" else None)
    for i, event in enumerate(events):
        print(i, event)
    print("raw observations", len(reader.log), "reported", any(e.hit(args.mark) for e in events))
    if args.verify:
        print("verified with", verify(row, program, args.word, reader, events, args.backend))


if __name__ == "__main__":
    main()
