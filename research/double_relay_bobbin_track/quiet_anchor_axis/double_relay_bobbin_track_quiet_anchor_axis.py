"""Exponential paired labels under one common stationary aperture.

Literal tag-system replay checks the full-size input and clock arithmetic.
A separate rank-5 fixture uses smaller ages to exercise the common search,
read the actual moving rays and run the stationary detector.
"""
from itertools import product
from typing import NamedTuple

from research.double_relay_bobbin_track.quiet.double_relay_bobbin_track_quiet import age, number
from research.double_relay_bobbin_track.quiet_anchor_four.double_relay_bobbin_track_quiet_anchor_four import RELAY
from research.double_relay_bobbin_track.quiet_anchor_station.double_relay_bobbin_track_quiet_anchor_station import Install, replay
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import binary
from research.track.beacon.track_beacon import distance, walk
from research.watch.ray.watch_ray import Reader, FINISH, hop, key

STRIDE = (1 << 9)*65535


def words(n):
    return tuple("".join(v) for v in product("01", repeat=n))


def put(w, j, b):
    if not 0 <= j <= len(w) or b not in (0, 1):
        raise ValueError("bad label or axis")
    return w[:j]+str(int(b))+w[j:]


def block(hot, x):
    return f"0{1-int(x)}{int(hot)}{x}0{int(hot)}0"


def data(w, j=None):
    """No marker when j is absent."""
    return "".join(block(i == j, x) for i, x in enumerate(binary(w)))


def surcharge(j):
    return 2*(256**2+256**5) << (56*j)


def room(r):
    if r < 0:
        raise ValueError("negative free width")
    return r+(r+1).bit_length()+4


class Check(NamedTuple):
    k: int
    initial: int
    generated: str
    appendant: int


def branch(w, j, b):
    """Run all FIFO commands. Bound both sides of every legal appointment."""
    x = put(binary(w), j, b)
    m = len(x)
    v = data(x, j)
    tape = encode(v)
    before = age(0, tape)
    if before != age(0, encode(data(x)))+surcharge(j):
        raise ArithmeticError("marker age shift")
    if age(0, encode(data("1"+w))) != age(0, encode(data("0"+w)))+STRIDE:
        raise ArithmeticError("translation by one")
    k = 112*m+56
    program = RELAY.program
    for i, (phase, tail) in enumerate(program.states(tape, k)):
        if i == len(tape):
            middle = len(tail)
    _, out = RELAY.replay(0, v)
    if (i, phase, middle, len(tape), tail, out) != (
            k, 0, 56*(m+1), 56*m, encode(out), "101101"*b):
        raise AssertionError("generation mismatch")
    if RELAY.replay(0, out) != (0, out):
        raise AssertionError("regrowth mismatch")
    a, c = (tail+"00")[:2]
    app = program.rules[(k+1) % 8] if c == "1" else ""
    if a != "0" or len(app) != 32*b:
        raise AssertionError("second command mismatch")
    elapsed = age(k, tail)-before
    low = (1 << (k+50))+1-surcharge(j)
    high = low+STRIDE*(2 << (k-7))
    if not elapsed+(11 << k) < low <= high < elapsed+((5+(8 << 50)) << k):
        raise AssertionError("common interval mismatch")
    return Check(k, before, out, len(app))


def choose(m, power, f):
    """Return phase, marked coordinate and all qualifying matched pairs."""
    if m <= 0 or power <= 0:
        raise ValueError("expected positive width and anti-period")
    labels = words(m-1)
    for i in range(2*power+1):
        for j in range(m):
            good = tuple(w for w in labels
                         if not f(i, put(w, j, 0)) and f(i, put(w, j, 1)))
            if 8*m*len(good) >= 1 << m:
                return i, j, good
    raise ValueError("function fails the clock conditions")


def reduced(m=5, rank=5):
    """Small physical clock with adjacent, single-bit fields and no FIFO."""
    if not 1 <= m <= rank or not 3 <= rank <= 10:
        raise ValueError("fixture needs 1 <= m <= rank and 3 <= rank <= 10")
    d = distance(rank)
    period = 2 << rank
    taps = []
    state = 3
    for _ in range(period):
        taps.append((state >> d) & 1)
        state = walk(state, 1)

    def f(i, x):
        return taps[(4+2*number(x)+2*i) % period]

    i, j, family = choose(m, 1 << (rank-1), f)
    tick = period+1+2*i
    for w, b in product(family, (0, 1)):
        x = put(w, j, b)
        row = walk(3, 3+2*number(x))
        start = sum(((row >> t) & 1) << (d-t) for t in range(d+1))
        state, path = start, []
        for _ in range(tick):
            path.append(key(state))
            state = hop(state)
        reader = Reader(0, (0,), start, 0, tuple(path), 0, (), FINISH, "")
        yield i, j, w, b, Install(rank-2, (), tick-(1 << rank), reader)


def physical(m=5, rank=5, backend="auto"):
    """Compare rows and pulse interventions at one shared physical appointment."""
    seen = set()
    common = None
    for i, j, w, b, install in reduced(m, rank):
        if install.reader.initial in seen:
            raise AssertionError("lost label")
        seen.add(install.reader.initial)
        record = replay(install, backend)
        u, y, pulse = record.report
        t, s, val = record.capture
        if val != b or pulse == b:
            raise AssertionError("wrong contact")
        row = install.cone()
        _, (west,) = sample(row, [(t, -64, s+64)], backend)
        if common is not None and common != (t, s, west):
            raise AssertionError("west changed")
        common = t, s, west
        _, (edit,) = sample(row, [(t, s, 1)], backend, flip=(u, y))
        if int(edit) == val:
            raise AssertionError("earlier raw flip failed to propagate")
        yield i, j, w, b, record


if __name__ == "__main__":
    print("Full-size literal FIFO at width five")
    for b in (0, 1):
        print(b, branch("0110", 2, b))
    print("Separate rank-5 Rule 30 aperture")
    for result in physical():
        print(result)
