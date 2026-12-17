"""Online countdown for a stored, self-delimiting two-counter table.

Only the countdown survives a tick. At zero, a snapshot supplies the
table, PC, balances, output bit and calibration for the next reload.
An edited gate selects the slower unbounded-width calibration path.
"""

import argparse
from dataclasses import dataclass
from typing import Callable

from research.compass_growth.counter_table import compass_growth_counter_table as geometry
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row, binary
from research.two_ray.overview.two_ray import State, snapshot, validate
from research.two_ray.overview.two_ray_stored import decode, program


def tag(table, label):
    k = len(table)-1
    validate(table, State(label, 0, 0))
    bits = program(table)+tuple(int(i == label) for i in range(k))
    return sum(b << i for i, b in enumerate(bits))


def size(k):
    return (k+1)*(4+2*k)+k


def unpack(value):
    if value <= 0:
        raise ValueError("missing program header")
    k = (value & -value).bit_length()-1
    length = size(k)-k
    table = decode(tuple((value >> i) & 1 for i in range(length)))
    field = value >> length
    label = (field & -field).bit_length()-1 if field else k
    if not 0 <= label <= k or tag(table, label) != value:
        raise ValueError("invalid control word")
    return table, label


def encode(table, c):
    validate(table, c)
    return geometry.encode(State(tag(table, c.pc), c.x, c.y))


def parse(word):
    def group(start):
        n = i = 0
        while start < len(word) and word[start] == "1":
            if start+1 >= len(word):
                raise ValueError("truncated pair")
            n |= int(word[start+1]) << i
            start += 2
            i += 1
        if start >= len(word):
            raise ValueError("missing separator")
        return n, start+1

    binary(word)
    value, pos = group(0)
    x, pos = group(pos)
    if pos == len(word):
        raise ValueError("missing final operand")
    table, q = unpack(value)
    return table, State(q, x, int(word[pos:][::-1], 2))


def plan(table, c, width):
    encoded = State(tag(table, c.pc), c.x, c.y)
    return geometry.place((1 << size(len(table)-1))-1, encoded, table[c.pc][0], width)


def install(word):
    """Absolute marker date selecting the finite input patch."""
    return plan(*parse(word), 0)


@dataclass(frozen=True)
class Probe:
    """A measured span and access to the raw suffix at a requested address."""

    width: int
    suffix: Callable[[geometry.Header], str]

    @classmethod
    def capture(cls, row):
        if row.left != "0" or row.right != "0" or "1" not in row.data:
            raise ValueError("expected a nonempty finite crop")
        first = row.start+row.data.index("1")
        last = row.start+row.data.rindex("1")
        return cls(last-first, lambda h: cone(row, last+h.ray, last+1))

    @classmethod
    def marker(cls, date):
        """Exact marker measurements without allocating the entire crop."""
        def suffix(h):
            bits = snapshot(date, h.radix.bit_length()-1)
            return format(bits & ((1 << (1-h.ray))-1), f"0{1-h.ray}b")
        return cls(2*date, suffix)

    def flip(self, port):
        if not -self.width < port < 0:
            raise ValueError("expected an interior edit")

        def suffix(h):
            bits = self.suffix(h)
            if port < h.ray:
                return bits
            j = port-h.ray
            return bits[:j]+str(int(bits[j]) ^ 1)+bits[j+1:]

        return Probe(self.width, suffix)


@dataclass(frozen=True)
class Read:
    table: tuple
    gate: geometry.Decision


def observe(probe):
    """Interpret a post-write row with no supplied table or label count."""
    width = probe.width-2
    if width < 1:
        raise ValueError("bad width")
    b = 1 << ((width.bit_length()-1)//4)
    value = width//(2*b**3) % b
    table, label = unpack(value)
    h = geometry.header((1 << size(len(table)-1))-1, width)
    post = geometry.Window(probe.width, probe.suffix(h))
    return Read(table, geometry.read_instruction(table, h, label, post))


@dataclass(frozen=True)
class Deferred:
    """A fresh calibration would first wait 2**power ticks."""

    power: int


def tick(remaining, probe):
    """Return next countdown and optional report. Only zero needs a crop."""
    if remaining < 0:
        raise ValueError("negative timer")
    if remaining:
        return remaining-1, None
    event = observe(probe)
    table, c = event.table, event.gate.target
    candidate = plan(table, c, probe.width)
    t = probe.width//2
    if probe.width % 2 or probe.suffix(candidate.address) != candidate.suffix(t):
        l = max(size(len(table)-1), 2*(c.x+c.y)+4)
        return Deferred(probe.width+l), event
    return candidate.date-t, event


@dataclass(frozen=True)
class Visit:
    tick: int
    remaining: int
    probe: Probe
    read: Read


def run(word, count):
    """Skip runs of pure decrements. The observer sees only the latest snapshot."""
    if count < 0:
        raise ValueError("negative count")
    start = install(word).date
    remaining, elapsed = 1, 0
    for _ in range(count):
        elapsed += remaining
        probe = Probe.marker(start+elapsed)
        remaining, event = tick(0, probe)
        if isinstance(remaining, Deferred) or remaining <= 0:
            raise AssertionError("invalid unedited countdown")
        yield Visit(elapsed, remaining, probe, event)
        elapsed += 1


def full_check(backend="auto"):
    """Check the entire first physical input and the next ordinary snapshot."""
    table = (("halt",),)
    word = encode(table, State(0, 0, 0))
    t = install(word).date
    name, (first, second) = sample(Row("1"), [
        (t, -t-2, 2*t+5), (t+1, -t-4, 2*t+9),
    ], backend)
    seed = Row(first, -2*t-2)
    post = Row(second, -2*t-4)
    _, (later,) = sample(seed, [(1, post.start, len(second))], backend)
    if later != second:
        raise AssertionError("seed disagrees with first physical tick")
    timer, event = tick(1, Probe.capture(seed))
    if timer or event is not None:
        raise AssertionError("unexpected initial event")
    timer, event = tick(timer, Probe.capture(post))
    visit, = run(word, 1)
    if (timer, event) != (visit.remaining, visit.read) or not event.gate.alarm:
        raise AssertionError("sparse and full observations disagree")
    site = 1+event.gate.port
    j = site-post.start
    changed = Row(second[:j]+str(post[site] ^ 1)+second[j+1:], post.start)
    delay, alt = tick(0, Probe.capture(changed))
    if not isinstance(delay, Deferred) or alt.gate.alarm:
        raise AssertionError("missed physical intervention")
    return name, t, site, delay.power


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--count", type=int, default=3)
    parser.add_argument("--full", action="store_true", help="add a complete HALT cone")
    args = parser.parse_args()
    table = (("decX", 0, 1), ("halt",))
    word = encode(table, State(0, args.x, args.y))
    print("input", word)
    for v in run(word, args.count):
        print(v.tick, v.read, "reload", v.remaining)
    if args.full:
        print("full cone", *full_check())
