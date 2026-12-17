"""A width-only appointment for four independent bit combinations.

The actual eight-rule FIFO is replayed in full. At its minimum rank of
158 the clock search is too large to replay, so raw Rule 30 readings
and stationary interventions use a separate reduced-rank fixture.
"""
from itertools import product
from typing import NamedTuple

from research.double_relay_bobbin_track.quiet.double_relay_bobbin_track_quiet import age
from research.double_relay_bobbin_track.quiet_anchor_station.double_relay_bobbin_track_quiet_anchor_station import Install, replay
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import Machine, encode
from research.general.orbits.orbits import sample
from research.track.beacon.track_beacon import distance, walk
from research.watch.ray.watch_ray import Reader, FINISH, hop, key


RELAY = Machine(lambda p, b: 1-b, lambda p, q, b: "101" if b and not q else "")
GAP = 1 << 24


def data(n, z, a, b):
    if n < 0 or {z, a, b} - {0, 1}:
        raise ValueError("expected nonnegative padding and three bits")
    return "".join(map(str, (1-a, int(a), 1-z, 1-b, int(b), int(z))))+"0"*n


class Branch(NamedTuple):
    commands: int
    initial_age: int
    middle: int
    generated: str
    tail_write: int


def branch(n, z, a, b):
    """Actual FIFO plus bounds valid for every admissible common clock."""
    word = data(n, z, a, b)
    tape = encode(word)
    t0 = age(0, tape)
    ref = age(0, encode(data(n, z, 0, 0)))
    if t0 != ref+510*(a+GAP*b):
        raise AssertionError("initial offsets")
    k = 156+12*n
    program = RELAY.program
    for i, (phase, tail) in enumerate(program.states(tape, k)):
        if i == len(tape):
            middle = len(tail)
    q, out = RELAY.replay(0, word)
    if (i, phase, middle, tail) != (k, 4*q, 108+4*n, encode(out)):
        raise AssertionError("wrong generation boundary")
    if out != "101"*((1-a)+(b != z)):
        raise AssertionError("wrong exception")
    for p in (0, 1):
        if RELAY.replay(p, out)[1] != out:
            raise AssertionError("live word failed to regrow")
    first, second = (tail+"00")[:2]
    app = program.rules[(k+1) % 8] if second == "1" else ""
    if first != "0" or len(app) != (32 if out else 0):
        raise AssertionError("wrong resumed command")
    # Both possible calibrations of the prior raw opening fit strictly
    # between the last command and every admissible common appointment.
    elapsed = age(k, tail)-t0
    last = (elapsed + (11 << k))
    base = 1 << (k+50)
    latest = base+510*((1 << (k+2))-1)-ref
    if not (last < base-ref <= latest < elapsed+((5+(8 << 50)) << k)):
        raise AssertionError("insufficient common interval")
    return Branch(k, t0, middle, out, len(app))


def seek(f, power, gap):
    """Find a high pair followed by a mixed pair on the same rectangle."""
    if power <= 0 or gap <= 0 or power % (2*gap):
        raise ValueError("twice the gap must divide the anti-period")
    for i in range(2*power):
        if f(i) == f(i+gap) == 1 and f(i+1) != f(i+1+gap):
            return i, f(i+1)
    raise ValueError("missing anti-periodicity")


def reduced(rank=5, gap=2):
    """Common small reference search with the same 510-tick stride.

    This fixture omits the FIFO and truncates the two input offsets
    modulo the physical period of its own rank.
    """
    if not 3 <= rank <= 12:
        raise ValueError("fixture rank must be in 3..12")
    d = distance(rank)
    period = 2 << rank

    def f(i):
        return (walk(3, 510*i % period) >> d) & 1

    i, z = seek(f, 1 << (rank-1), gap)
    tick = period+(510*i % period)-3
    for a, b in product((0, 1), repeat=2):
        dt = (3+510*(a+gap*b)) % period
        row = walk(3, dt)
        initial = sum(((row >> j) & 1) << (d-j) for j in range(d+1))
        x, history = initial, []
        for _ in range(tick):
            history.append(key(x))
            x = hop(x)
        reader = Reader(0, (0,), initial, 0, tuple(history), 0, (), FINISH, "")
        yield z, a, b, Install(rank-2, (), tick-(1 << rank), reader)


def physical(rank=5, gap=2, backend="auto"):
    """Replay both single-cell interventions and check shared strict west."""
    shared = None
    for z, a, b, setup in reduced(rank, gap):
        result = replay(setup, backend)
        u, j, active = result.report
        t, s, capture = result.capture
        if active != (a and b == z):
            raise AssertionError("wrong physical corner")
        row = setup.cone()
        _, (west,) = sample(row, [(t, -64, s+64)], backend)
        if shared is not None and shared != (t, s, west):
            raise AssertionError("west changed")
        shared = t, s, west
        _, (edit,) = sample(row, [(t, s, 1)], backend, flip=(u, j))
        if int(edit) != 1-capture:
            raise AssertionError("earlier raw flip failed to propagate")
        yield z, a, b, result


if __name__ == "__main__":
    print("literal FIFO for both possible polarities")
    for z, a, b in product((0, 1), repeat=3):
        print(z, a, b, branch(0, z, a, b))
    print("reduced-rank physical fixture")
    for result in physical():
        print(result)
