"""Many complete two-control squares at one stationary aperture.

Literal FIFO replay checks both nonlinear inputs and arbitrary labels.
A separate reduced-rank clock exercises the bounded search on real
Rule 30 colors and the fixed detector on every accepted input.
"""
from itertools import product
from typing import NamedTuple

from research.double_relay_bobbin_track.quiet.double_relay_bobbin_track_quiet import age, number
from research.double_relay_bobbin_track.quiet_anchor_axis.double_relay_bobbin_track_quiet_anchor_axis import put, words
from research.double_relay_bobbin_track.quiet_anchor_four.double_relay_bobbin_track_quiet_anchor_four import RELAY
from research.double_relay_bobbin_track.quiet_anchor_station.double_relay_bobbin_track_quiet_anchor_station import Install, replay
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary
from research.track.beacon.track_beacon import distance, walk
from research.watch.ray.watch_ray import Reader, FINISH, hop, key

STRIDE = (1 << 9)*((1 << 32)-1)
TWO = tuple(product((0, 1), repeat=2))


def room(r):
    if r < 0:
        raise ValueError("negative free width")
    return 12+r+2*((r+1).bit_length()-1)


def block(x, mark=None):
    name = {None: "000", 0: "110", 1: "011"}[mark]
    return f"0{1-x}{name}{x}0"


def neutral(v):
    return "".join(block(int(x)) for x in v)


class Gate(NamedTuple):
    j: int
    k: int
    a: int
    b: int

    def vector(self, w, x, y):
        return put(put(w, self.k, y), self.j+1, x)

    def data(self, w, x, y):
        v = [block(int(c)) for c in binary(w)]
        v.insert(self.k, block(y, self.b))
        v.insert(self.j+1, block(x, self.a))
        return "".join(v)

    def weight(self, x, y):
        return (self.a ^ x)+(self.b ^ y)

    def surcharge(self):
        def fee(p, r):
            return 2*(256**(p+2)+256**(p+3)) << (56*r)
        return fee(self.a, self.j+1)+fee(self.b, self.k+(self.k > self.j))


class Check(NamedTuple):
    k: int
    initial: int
    generated: str
    appendant: int


def branch(g, w, x, y):
    """Run the exact tag program and verify the synchronization margins."""
    if max(g.j, g.k) > len(w) or min(g.j, g.k) < 0:
        raise ValueError("axis outside the available coordinates")
    if (g.a, g.b) not in TWO or (x, y) not in TWO:
        raise ValueError("expected bit controls")
    v = g.vector(w, x, y)
    m = len(v)
    tape = encode(g.data(w, x, y))
    before = age(0, tape)
    if before != age(0, encode(neutral(v)))+g.surcharge():
        raise ArithmeticError("nonconstant gate bias")
    for prefix, factor in (("", 1), ("0", 1 << 56)):
        high = age(0, encode(neutral(prefix+"1"+w)))
        low = age(0, encode(neutral(prefix+"0"+w)))
        if high != low+factor*STRIDE:
            raise ArithmeticError("bad coordinate translation")
    k = 112*m+112
    program = RELAY.program
    for i, (phase, tail) in enumerate(program.states(tape, k)):
        if i == len(tape):
            middle = len(tail)
    _, out = RELAY.replay(0, g.data(w, x, y))
    if (i, phase, middle, len(tape), tail, out) != (
            k, 0, 56*(m+2), 56*m, encode(out), "101101"*g.weight(x, y)):
        raise AssertionError("generation mismatch")
    if RELAY.replay(0, out) != (0, out):
        raise AssertionError("regrowth mismatch")
    a, c = (tail+"00")[:2]
    app = program.rules[(k+1) % 8] if c == "1" else ""
    if a != "0" or len(app) != 32*bool(out):
        raise AssertionError("second command mismatch")
    elapsed = age(k, tail)-before
    low = (1 << (k+98))+1-g.surcharge()
    high = low+STRIDE*(2 << (k-7))
    if not elapsed+(11 << k) < low <= high < elapsed+((5+(8 << 98)) << k):
        raise AssertionError("common interval mismatch")
    return Check(k, before, out, len(app))


def choose(m, power, f):
    """Return a phase, marked axes, polarities and all matching labels."""
    if m < 2 or power <= 0:
        raise ValueError("expected at least two fields and positive anti-period")
    labels = words(m-2)
    for i in range(2*power+1):
        colors = {w: f(i, w) for w in words(m)}
        for j, k in product(range(m-1), repeat=2):
            squares = {p: [] for p in TWO}
            g = Gate(j, k, 0, 0)
            for w in labels:
                lows = [p for p in TWO if not colors[g.vector(w, *p)]]
                if len(lows) == 1:
                    squares[lows[0]].append(w)
            for (a, b), good in squares.items():
                if 32*(m-1)**2*len(good) >= 1 << (m-1):
                    return i, Gate(j, k, a, b), tuple(good)
    raise ValueError("function fails the clock conditions")


def reduced(m=7, rank=7):
    """Small physical fixture. Single-bit age fields replace the full FIFO."""
    if not 2 <= m <= rank or not 3 <= rank <= 10:
        raise ValueError("fixture needs 2 <= m <= rank and 3 <= rank <= 10")
    d = distance(rank)
    period = 2 << rank
    taps = []
    state = 3
    for _ in range(period):
        taps.append((state >> d) & 1)
        state = walk(state, 1)

    def f(i, v):
        return taps[(4+2*number(v)+2*i) % period]

    i, g, family = choose(m, 1 << (rank-1), f)
    tick = period+1+2*i
    for w, (x, y) in product(family, TWO):
        v = g.vector(w, x, y)
        row = walk(3, 3+2*number(v))
        start = sum(((row >> t) & 1) << (d-t) for t in range(d+1))
        state, path = start, []
        for _ in range(tick):
            path.append(key(state))
            state = hop(state)
        reader = Reader(0, (0,), start, 0, tuple(path), 0, (), FINISH, "")
        yield i, g, w, x, y, Install(rank-2, (), tick-(1 << rank), reader)


def physical(m=7, rank=7, backend="auto"):
    """Verify the shared west, distinct inputs, both edits and all deadlines."""
    seen = set()
    common = None
    for i, g, w, x, y, install in reduced(m, rank):
        if install.reader.initial in seen:
            raise AssertionError("lost input")
        seen.add(install.reader.initial)
        record = replay(install, backend)
        u, j, pulse = record.report
        t, s, val = record.capture
        if val != bool(g.weight(x, y)) or pulse == val:
            raise AssertionError("wrong contact")
        row = install.cone()
        _, (west,) = sample(row, [(t, -64, s+64)], backend)
        if common is not None and common != (t, s, west):
            raise AssertionError("west changed")
        common = t, s, west
        _, (edit,) = sample(row, [(t, s, 1)], backend, flip=(u, j))
        if int(edit) == val:
            raise AssertionError("earlier raw flip failed to propagate")
        yield i, g, w, x, y, record


if __name__ == "__main__":
    print("Literal FIFO at width six, gate (0,1,1,0)")
    for x, y in TWO:
        v = branch(Gate(0, 1, 1, 0), "0110", x, y)
        print(x, y, v.k, repr(v.generated), v.appendant)
    print("Separate reduced-rank Rule 30 aperture")
    for result in physical():
        print(result)
