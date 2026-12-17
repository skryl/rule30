"""Replay a phase-masked Rule 30 queue through its original read times.

The loader and reader never consult a source interpreter. The independent
audit compares the resulting trace with a conventional cyclic tag run.
"""
from dataclasses import dataclass
from itertools import product

from research.compass.tally.compass_tally import calibration
from research.general.orbits.orbits import sample
from research.penta.veil.penta_veil import MATCH, Q, Cell, Rays, dimensions, rep, step
from research.general.rule30.rule30 import Row, binary


def fit(word, pad):
    if not binary(word):
        raise ValueError("expected a nonempty input")
    binary(pad)
    s = 0
    for i, d in enumerate(word + pad):
        a = calibration(Q.header, Q.distance(3*i), Q.P * (s + 16*rep(i)) + 1)
        if a != (i+1 == len(word)):
            s += 8**i
        if calibration(Q.header, Q.distance(3*i+1), Q.P*s + 1) != int(d):
            s += 2 * 8**i
    return s


def install(word, pad, backend="auto"):
    """Only the literal input and the freely chosen pad are loaded."""
    age = Q.P * fit(word, pad) + 1
    depth = 2 * (Q.P * 3 * rep(len(word + pad)) + 1)
    name, (bits,) = sample(Row(Q.header), [(age, age-depth, depth+len(Q.header))], backend)
    return name, Row(bits, -depth)


def dates(a, k):
    """Two chronological repeat slots. Direct simulation is exponential."""
    if min(a, k) < 0:
        raise ValueError("need nonnegative write bound and command index")
    first = 4 * 8**((3+a)*k)
    return first, first + 2*8**k


@dataclass(frozen=True)
class Event:
    timer: int
    head: Cell
    masks: tuple[Cell, ...]
    startup: bool
    pick: int



def walk(program, sensor):
    """Only the virtual date t persists across iterations."""
    t = 0
    while True:
        startup = t % 8 == 0
        k, _, m = dimensions(t)
        delay = 0 if startup else 4*rep(m) + 1

        # Veil checks ordering in the virtual time frame. Its
        # sensor sees a translated orbit after the base delay.
        def shift(c, n):
            return Cell(c.tick+n, c.site+n, c.bit)

        def read(u, rank):
            return shift(sensor(u + delay, rank), -Q.P * delay)

        move = step(program, read, t)
        if move is None:
            break
        pick = 0 if startup else (t + 8**k + delay) // (2*8**k) % 2
        yield Event(t, shift(move.head, Q.P * delay),
                    tuple(shift(c, Q.P * delay) for c in move.keys), startup, pick)
        t = move.next_time


def audit(word, pad, program, commands, backend="auto"):
    """Independent source check, then a native replay on the same row."""
    name, row = install(word, pad, backend)
    trace = walk(program, Rays(row))
    flags = [next(trace) for _ in word]
    if any(not x.startup for x in flags) or [x.head.bit for x in flags] != [0]*(len(word)-1)+[1]:
        raise AssertionError("bad startup flags")
    events = []
    for k, (_, v) in enumerate(program.states(word, commands)):
        if not v:
            if next(trace, None) is not None:
                raise AssertionError("missed empty queue")
            break
        if k == commands:
            break
        event = next(trace)
        if event.startup or event.head.bit != int(v[0]):
            raise AssertionError("bad physical read")
        events.append(event)
        if k < len(word):
            if event.pick:
                raise AssertionError("unexpected choice at an initial symbol")
        else:
            if event.head.tick >= Q.P * dates(max(map(len, program.rules)), k)[0]:
                raise AssertionError("late original read")
            active = pad[k-len(word):k-len(word)+len(v)]
            if len(active) == len(v):
                value = sum((6 if a == b else 4)*8**i
                            for i, (a, b) in enumerate(zip(v, active, strict=True)))
                if event.head.tick != Q.P * 8**k * (value + 2):
                    raise AssertionError("bad absolute read date")
                if event.pick != int(v[0] != active[0]):
                    raise AssertionError("bad phase selection")
    visits = [c for x in flags + events for c in (x.head, *x.masks)]
    _, bits = sample(row, [(c.tick, c.site, 1) for c in visits], name)
    if bits != [str(c.bit) for c in visits]:
        raise AssertionError("independent replay disagrees")
    return name, events


if __name__ == "__main__":
    for w in ("10", "01"):
        for a, b in product("01", repeat=2):
            runner, visits = audit(w, a+b, MATCH, 4)
            x = visits[-1]
            print(runner, w, a+b, "choices", "".join(str(y.pick) for y in visits[2:]),
                  "read", x.head.tick, x.head.site, x.head.bit)
