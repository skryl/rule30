"""Program-independent stationary calibration for stored DECJZ edits.

No source states beyond launch enter the calibration. The replay
evolves the edited upper suffix from the actual post-write crop.
See README.md for detector limitations.
"""

import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.compass_growth.counter_delay.compass_growth_counter_delay import group
from research.compass_growth.counter_stored.compass_growth_counter_stored import State, encode, install, observe, parse, run, size
from research.compass_growth.counter_table.compass_growth_counter_table import Decision, header
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.two_ray.overview.two_ray import distances, snapshot


def pack(table, c, n, wide=False):
    return str(int(bool(wide)))+group(n)+encode(table, c)


def unpack(word):
    if not binary(word):
        raise ValueError("empty guard input")
    j, n = 1, 0
    while j < len(word) and word[j] == "1":
        if j+1 >= len(word):
            raise ValueError("truncated height digit")
        n |= int(word[j+1]) << (j//2)
        j += 2
    if j >= len(word) or word[1:j+1] != group(n):
        raise ValueError("invalid height field")
    table, c = parse(word[j+1:])
    return table, c, n, word[0] == "1"


@lru_cache(maxsize=64)
def phase(count):
    """Temporal pivot slots, including the flight time of each pivot."""
    if count < 0:
        raise ValueError("negative phase length")
    a = 0
    for j, d in enumerate(distances(count)):
        a += (snapshot(a+d, j+1) >> d) << j
    return a


def raw(bits, depth):
    """Observe site 0 and all cells to its right up to the arrival."""
    crop = Row(f"{bits:0{depth+1}b}"[::-1], -depth)
    _, rows = sample(crop, [(i, 0, depth+1) for i in range(depth+1)], "python")
    return tuple(rows)


def profile(depth):
    """Invert the all-one suffix for the full universal detector record."""
    if depth < 0:
        raise ValueError("negative depth")
    bits = [1]*(depth+1)
    rows = []
    for j in range(depth, -1, -1):
        rows.append("".join(map(str, bits[j::-1]))+"0"*(depth-j))
        a = b = 0
        for i, v in enumerate(bits):
            bits[i] = v ^ (a | b)
            b, a = a, bits[i]
    return tuple(reversed(rows))


@dataclass(frozen=True)
class Response:
    tick: int
    site: int
    arrival: int
    original: tuple
    altered: tuple
    gate: Decision
    alternate: Decision

    def guard(self):
        """Shortest 0 then ones separating this intervention through its arrival."""
        for length in range(1, len(self.altered)):
            word = "0"+"1"*length
            if (self.altered[-1].startswith(word)
                    and not any(row.startswith(word) for row in self.original)):
                return word
        return None


@dataclass(frozen=True)
class Schedule:
    word: str
    n: int
    start: int
    offset: int
    pivots: tuple
    wide: bool

    def baseline(self):
        """Before offset even the right edge has not reached site 0."""
        d = self.pivots[-1]
        x = snapshot(self.start+self.offset, len(self.pivots))
        return raw(int(f"{x:0{d+1}b}"[::-1], 2), d)

    def replay(self):
        base = self.baseline()
        if self.wide:
            if base != profile(self.pivots[-1]):
                raise AssertionError("canonical guard and reverse profile disagree")
        elif any(base[j][0] != "0" for j in self.pivots):
            raise AssertionError("bright calibrated slot")
        for i, visit in enumerate(run(self.word, self.n+1)):
            gate = visit.read.gate
            table = visit.read.table
            if not table[gate.state.pc][0].startswith("dec"):
                continue
            if self.wide and i != self.n:
                continue
            h = header((1 << size(len(table)-1))-1, visit.probe.width-2)
            j = h.radix.bit_length()-2
            d = self.pivots[j]
            if d != -gate.port or visit.tick >= self.offset:
                raise AssertionError("bad gate address or exposure time")
            if self.wide and d != self.pivots[-1]:
                raise ValueError("choose odd label count or a stable level parity")
            # Bit zero is the active ray. A flip here persists under the
            # XOR rule, hence the canonical upper period still applies.
            bits = int(visit.probe.suffix(h)[::-1], 2)
            elapsed = (self.offset-visit.tick) % (1 << (j+1))
            original = raw(evolve(bits, elapsed), d)
            altered = raw(evolve(bits ^ 1, elapsed), d)
            if original != tuple(r[:d+1] for r in base[:d+1]):
                raise AssertionError("post-write crop lost the original detector cone")
            if (altered[:-1] != original[:-1] or altered[-1][1:] != original[-1][1:]
                    or altered[-1][0] == original[-1][0]):
                raise AssertionError("bad intervention front")
            alternate = observe(visit.probe.flip(gate.port)).gate
            yield Response(visit.tick, visit.tick-self.offset-d, self.offset+d,
                           original, altered, gate, alternate)


def prepare(word):
    table, c, n, wide = unpack(word)
    record = encode(table, c)
    launch = install(record)
    count = launch.address.radix.bit_length()-1+2*n
    pivots = distances(count)
    height = 4*count+4
    offset = (1 << height)-launch.date
    offset += -1-pivots[-1] if wide else phase(count)
    return Schedule(record, n, launch.date, offset, pivots, wide)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("--wide", action="store_true", help="guard the last DECJZ")
    args = parser.parse_args()
    table = (("decX", 0, 1), ("halt",))
    record = pack(table, State(0, args.n, 0), args.n, args.wide)
    schedule = prepare(record)
    print("offset", schedule.offset, "pivots", schedule.pivots)
    print("origin from first arrival", "".join(row[0] for row in schedule.baseline()))
    for result in schedule.replay():
        print("gate", result.gate.state, "tick", result.tick, "site", result.site)
        print("ordinary", result.gate.target, "edited", result.alternate.target)
        print("arrival", result.arrival, result.original[-1][:3], "to", result.altered[-1][:3])
        if args.wide:
            print("first-hit guard", result.guard())
