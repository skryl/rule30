"""Sparse Rule 30 replay of the stationary two-counter comparator.

The terminal cone is translated by 13 * station, as in SealReplay.
It contains the actual last two gates and the first 26 subsequent
ticks of a nearby receiver. The far detector's all-time statement
uses the Lean proof. See README.md.
"""

import argparse
from dataclasses import dataclass
from math import isqrt

from research.compass_growth.counter_stop.compass_growth_counter_stop import PATTERN
from research.compass_growth.counter_stored.compass_growth_counter_stored import Probe, Read, observe, size, tag
from research.compass_growth.counter_table.compass_growth_counter_table import Header, header
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two_ray.overview.two_ray import State, advance


MACHINE = (("decX", 1, 0), ("decY", 0, 2), ("halt",))

# Direct powers-of-two samples of the one-bit marker, clipped to 128
# bits. See the reproduction loop in README.md.
PIVOTS = (
    1, 3, 4, 6, 7, 9, 15, 16, 24, 25, 27, 29, 34, 36, 37, 39, 41, 43,
    48, 49, 51, 54, 55, 58, 60, 63, 64, 66, 69, 70, 72, 74, 77, 79, 80,
    82, 84,
)


def depth(index):
    if not 0 <= index < len(PIVOTS):
        raise ValueError(f"pivot {index} outside replay table ending at {len(PIVOTS)-1}")
    return PIVOTS[index]


def address(table, pc, total, index):
    level = max(size(len(table)-1), 2*total+4)
    prior = index-level
    if prior < 0 or prior % 2:
        raise ValueError("index incompatible with program or total")
    return Header(prior, tag(table, pc), total, depth(index)-prior, 2 << index)


def plan(table, c, width):
    total = c.x+c.y
    level = max(size(len(table)-1), 2*total+4)
    prior = 2*(max(0, (width.bit_length()-1)//4+1-level)//2)
    h = address(table, c.pc, total, level+prior)
    active = c.y if table[c.pc][0].endswith("Y") else c.x
    return h.start+(-h.ray-1)//2-active


@dataclass(frozen=True)
class Layout:
    start: int
    tick: int
    pivot: int
    mark: int

    @property
    def key(self):
        return 13+103*(self.tick+1)+(self.pivot+2)-self.start

    @property
    def station(self):
        return 8*(self.tick+1)+11*self.key**2

    @property
    def target(self):
        return 13+13*self.station

    @property
    def arrival(self):
        return self.tick+1+2*self.target

    def pos(self, t):
        return self.target+self.pivot+2-(self.tick+1)+t


def layout(x, y):
    """Schedule a test without choosing either exit or iterating the source."""
    if min(x, y) < 0:
        raise ValueError("negative register")
    n, total = min(x, y)+1, x+y+2
    index = max(size(2), 2*total+4)
    begin = address(MACHINE, 0, total, index)
    end = address(MACHINE, 0, total-2*n, index+4*n)
    anchor = begin.start+(-begin.ray-1)//2
    tick = end.start+(-end.ray+1)//2+n-anchor
    return Layout(anchor-(x+1), tick, -end.ray, 2*n)


def span(right):
    """Equivalent to Seal.root's bounded square search."""
    if right < 0:
        raise ValueError("negative right edge")
    k = isqrt(right//143)
    return 2*(right-143*k*k-k)


def scan(right, word):
    """Decode the table, operands, branch and next delay from one suffix."""
    width = span(right)
    report = observe(Probe(width, lambda h: word[h.ray-1:]))
    return report, plan(report.table, report.gate.target, width)-width//2


def suffix(date, h):
    """The actual bits on rays h.ray through 0 at an absolute marker date."""
    phase = date % h.radix
    if phase > -h.ray:
        raise ValueError("not a gate phase")
    width = 1-h.ray
    return f"{advance(1, phase, (1 << width)-1):0{width}b}"


def back(a, b, u):
    """One inverse step below a known pair. u[0] is never consulted."""
    out = [a, u[1] ^ (a | b)]
    for cell in u[2:]:
        out.append(cell ^ (out[-1] | out[-2]))
    return out


def patch(pre):
    """Crop Seal.localRow through the cone of the 28-tick diagnostic."""
    # At T+1, the pad lies strictly to the left of site 13.
    pad = [None] + [48 >> (7-i) & 1 if i <= 7 else PATTERN >> ((25-i) % 143) & 1
                    for i in range(1, 44)]
    # At T, the literal at 13 and the left neighbor at 12 are both zero.
    strip = [None, 0]+back(0, 0, pad)
    low = back(int(pre[0]), int(pre[1]), strip[:44])
    return Row("".join(map(str, low[:0:-1]))+pre, -30)


@dataclass(frozen=True)
class Gate:
    tick: int
    right: int
    pre: str
    post: str
    read: Read
    rest: int


@dataclass(frozen=True)
class Replay:
    layout: Layout
    visits: tuple
    first: int | None
    reversed_x: int | None
    reversed_y: int | None
    alternative: Read


def local(seed, expected, backend, flip=None):
    # The nearby detector is compared from its actual arming tick.
    socket = (2, 6, 8)
    gates = [(1, 12, 3), socket]
    windows = gates+[(t, -2, 4) for t in range(2, 29)]
    _, (wire, pad, *hits) = sample(seed, windows, backend, flip=flip)
    # sample() applies an intervention after observing its stated tick.
    if wire != "00"+str(expected) or pad[:7] != "0000110":
        raise AssertionError(("guard", wire, pad))
    if int(pad[-1]) != expected ^ (flip == (1, 14)):
        raise AssertionError(("second gate", wire, pad))
    first = next((t for t, word in enumerate(hits) if word == "0011"), None)
    if first != (None if expected ^ (flip is not None) else 26):
        raise AssertionError(("nearby detector", first, expected, flip))
    return first


def replay(x, y, backend="auto"):
    d = layout(x, y)
    visits = []
    c = State(0, x+1, y+1)
    tick = 1
    if d.start != plan(MACHINE, c, 0):
        raise AssertionError("launch date")
    for _ in range(d.mark+1):
        date = d.start+tick
        right = d.pos(tick)
        if span(right) != 2*date:
            raise AssertionError("width reconstruction")
        h = header((1 << size(2))-1, 2*(date-1))
        pre, post = suffix(date-1, h), suffix(date, h)
        _, (raw,) = sample(Row(pre, h.ray), [(1, h.ray+1, 1-h.ray)], backend)
        if raw != post:
            raise AssertionError(("ordinary Rule 30 write", raw, post))
        event, rest = scan(right, post)
        if (event.table, event.gate.state, event.gate.target) != (MACHINE, c, c.step(MACHINE)):
            raise AssertionError(("registers", c, event))
        if rest < 1 or event.gate.port != h.ray or event.gate.bit != int(post[0]):
            raise AssertionError(("wire or date", tick, event))
        visits.append(Gate(tick, right, pre, post, event, rest))
        c = event.gate.target
        tick += 1+rest
    gate = visits[-1]
    if (gate.tick, gate.right, gate.read.gate.port) != (d.tick, d.target+1+d.pivot, -d.pivot):
        raise AssertionError("terminal alignment")
    bit = gate.read.gate.bit
    if bit != int(x <= y) or (c.step(MACHINE).pc == 2) != (y < x):
        raise AssertionError("wrong machine verdict")
    alternate, _ = scan(gate.right, str(bit ^ 1)+gate.post[1:])
    if alternate.gate.state != gate.read.gate.state or alternate.gate.target.pc == c.pc:
        raise AssertionError("branch edit")
    seed = patch(gate.pre)
    return Replay(d, tuple(visits), local(seed, bit, backend),
                  local(seed, bit, backend, (1, 14)), local(seed, bit, backend, (2, 13)),
                  alternate)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--backend", default="auto",
                        choices=("auto", "python", "scalar", "avx2", "avx512"))
    args = parser.parse_args()
    try:
        result = replay(args.x, args.y, args.backend)
    except ValueError as error:
        parser.error(str(error))
    for gate in result.visits:
        print(gate.tick, gate.read.gate)
    print("nearby first hit after arming", result.first,
          "after X edit", result.reversed_x, "after Y edit", result.reversed_y)
    print("proved far detector tick", result.layout.arrival if result.first is not None else None)
