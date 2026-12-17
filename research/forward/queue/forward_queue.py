"""Read the original Queue through sparse samples of one absolute site.

The external observer uses calibration signs and unbounded integer clocks.
The optional moving-site replay only checks the results of the observer.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.overview.compass_queue import encode, header
from research.compass.tally.compass_tally import Board, calibration
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program


@dataclass(frozen=True)
class Wiring:
    board: Board
    entries: tuple
    site: int
    distances: tuple

    def tick(self, depth):
        return self.distances[depth]+self.site

    def dates(self):
        return tuple(self.tick(j) for j in range(len(self.distances)) if j % 3)

    def sign(self, elapsed, depth):
        """One program-dependent bit indexed by a strobe residue."""
        inverse = (-elapsed) % (2 << depth)
        time = self.board.P*inverse+1+self.tick(depth)
        return calibration(self.board.header, self.distances[depth], time)


@lru_cache(16)
def wiring(program, site, bound):
    if bound < 0:
        raise ValueError("Use a nonnegative step bound")
    data = header(program)
    panel = Board(0, data)
    width = len(data)//len(program.rules)
    entries = tuple((len(rule), int(data[j*width:(j+1)*width][::-1], 2))
                    for j, rule in enumerate(program.rules))
    distances = panel.offsets(3*bound+3)
    if site+distances[0] < 0:
        raise ValueError("Choose a site at or to the right of the first tap")
    return Wiring(panel, entries, site, distances)


@dataclass(frozen=True)
class Reading:
    address: int
    elapsed: int
    phase: int
    raw: tuple
    signs: tuple
    value: int | None
    pop: int
    end: int

    def detects(self, mark):
        if mark is None:
            return self.value is None
        return self.phase == mark and self.value == 1


@dataclass(frozen=True)
class Station:
    wire: Wiring
    raw: tuple

    def __post_init__(self):
        if len(self.raw) != len(self.wire.dates()) or any(b not in (0, 1) for b in self.raw):
            raise ValueError("Supply two sensor bits for each address")

    def read(self, index, elapsed, edge=None):
        """Read the next head. No access to the source tape or moving row."""
        j = 3*index
        x, y = self.raw[2*index:2*index+2]
        u = elapsed+(1 << j)
        a = self.wire.sign(u, j+1)
        second = None
        value = 1
        if x ^ a:
            u += 2 << j
            second = self.wire.sign(u, j+2)
            value = None if y ^ second else 0
        phase = index % len(self.wire.entries)
        end = u
        if value and edge is not None:
            end += self.wire.entries[phase][1] << (1+edge)
        return Reading(j, elapsed, phase, (x, y), (a, second), value, u, end)

    def scan(self, bound):
        elapsed = 0
        for index in range(bound+1):
            h = self.read(index, elapsed)
            if h.value is None:
                return h.address
            elapsed = h.pop
        return None

    def walk(self, bound):
        if bound < 0 or 2*bound+2 > len(self.raw):
            raise ValueError("Trial exceeds the stationary measurements")
        edge = self.scan(bound)
        elapsed = 0
        for index in range(bound+1):
            h = self.read(index, elapsed, edge)
            yield h
            if h.value is None:
                return
            if h.value and edge is not None:
                edge += 3*self.wire.entries[h.phase][0]
            elapsed = h.end

    def trial(self, bound, mark=None):
        return any(v.detects(mark) for v in self.walk(bound))


def observe(row, wire, backend="auto"):
    """This call receives only the two raw bits per address from Rule 30."""
    queries = [(t, wire.site, 1) for t in wire.dates()]
    used, values = sample(row, queries, backend)
    return used, Station(wire, tuple(map(int, values)))


def verify(row, station, bound, backend="auto"):
    """Separate replay of actual moving pop measurements.

    If the bounded trial has not yet seen the initial end it uses the
    initial physical scan. Otherwise these are the full command clocks.
    """
    q = station.wire
    samples = []
    for h in station.walk(bound):
        for k, u in enumerate((h.elapsed+(1 << h.address), h.pop)):
            if h.signs[k] is None:
                break
            t = q.board.P*u
            x = t-q.distances[h.address+k+1]
            samples.append(((t, x, 1), h.raw[k] ^ h.signs[k]))
    used, bits = sample(row, (query for query, _ in samples), backend)
    if tuple(map(int, bits)) != tuple(bit for _, bit in samples):
        raise AssertionError(("transport", samples, bits))
    return used


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--rules", default="1,0")
    parser.add_argument("--word", default="1")
    parser.add_argument("--site", type=int, default=0)
    parser.add_argument("--bound", type=int, default=3)
    parser.add_argument("--mark", type=int)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--backend", choices=("auto", "avx512", "avx2", "scalar", "python"),
                        default="auto")
    args = parser.parse_args()
    p = Program(tuple(args.rules.split(",")))
    if args.mark is not None and not 0 <= args.mark < len(p.rules):
        parser.error("Unknown instruction")
    row = encode(p, args.word, args.backend)
    q = wiring(p, args.site, args.bound)
    used, s = observe(row, q, args.backend)
    print("sensor", used, "site", q.site, "strobe period", q.board.P)
    print("initial end", s.scan(args.bound), "reported", s.trial(args.bound, args.mark))
    for n, r in enumerate(s.walk(args.bound)):
        print("ticks", q.dates()[2*n:2*n+2], r)
    if args.verify:
        print("independent moving replay", verify(row, s, args.bound, args.backend))


if __name__ == "__main__":
    main()
