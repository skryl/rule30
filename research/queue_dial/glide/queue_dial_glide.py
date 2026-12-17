"""One public Rule 30 trajectory. Native replay strips only the proven block periods."""
from dataclasses import dataclass
from math import isqrt

from research.compass_queue.overview.compass_queue import body
from research.flare.first.flare_first import bit, step
from research.general.orbits.orbits import cone, sample
from research.queue_dial.bearing.queue_dial_bearing import initial
from research.queue_dial.cursor.queue_dial_cursor import OutOfView
from research.queue_dial.gauge.queue_dial_gauge import Controls, push
from research.general.rule30.rule30 import Program


def block(lag):
    return 1 << (lag*lag)


def lag(t):
    return isqrt(t.bit_length()-1) if t else 0


def site(t):
    return t-lag(t)


def hop(t):
    j = lag(t)
    return t+(block(j+1)-block(j))


def displacement(program, w, row):
    needed = len(row.data)-2+3*len(w)+3*max(map(len, program.rules))+10
    return 143*(1+needed//143)


@dataclass(frozen=True)
class Probe:
    index: int
    offset: int
    early: int
    late: int

    @property
    def start(self):
        return block(self.index)+self.offset


@dataclass(frozen=True)
class Decision:
    state: Controls
    probes: tuple[Probe, ...]
    high: bool


def receiver(program, t, state, sense):
    """No access to seed, previous decisions, displacement or the elapsed queue age."""
    h = state.front
    while True:
        a = sense(t, 4*h)
        b = sense(t, 6*h)
        if a != b:
            high = a == bit(78-lag(t))
            break
        t = hop(t)
    t = hop(t)+h*(8 if high else 10)

    def sweep(width, count):
        nonlocal t
        t += width*count

    word = program.rules[state.slot] if high else ""
    r = push(state.rear, word, sweep)
    return t, Controls(8*h, r, (state.slot+1) % len(program.rules)), high


def observe(row, program, w, visits, west):
    z = displacement(program, w, row)
    current = int(cone(row, -west, len(row.data))[::-1], 2)
    clock = 0
    windows = []
    history = []
    decisions = []

    def sense(pulse, shift):
        nonlocal clock, current
        t = pulse+shift
        index = lag(t)
        d = index-z
        if d > west:
            raise OutOfView
        if d < 1 or index != lag(pulse):
            raise AssertionError("crossed block boundary")
        # QueueDialGlideBudget.replay. Skip the entire public block origin.
        reduced = t-block(index)
        if reduced < 1 or index*index < len(row.data)-2+d:
            raise AssertionError("invalid period reduction")
        if reduced not in cache:
            if reduced < clock:
                raise AssertionError("compressed phase went backwards")
            for _ in range(reduced-clock):
                current = step(current)
            clock = reduced
            cache[reduced] = current
        value = (cache[reduced] >> (west-d)) & 1
        windows.append((reduced, reduced-d, value))
        history.append((index, pulse-block(index), value))
        return value

    h = 1 << (len(row.data)-2)
    t = block(z+1)+1+2*h

    def sweep(width, count):
        nonlocal t
        t += width*count

    state = Controls(h, push(h, w, sweep), 0)
    for _ in range(visits):
        if state.front == state.rear:
            break
        cache = {}
        history.clear()
        old = state
        t, state, high = receiver(program, t, state, sense)
        probes = []
        for (i, a, x), (j, b, y) in zip(history[::2], history[1::2], strict=True):
            if (i, a) != (j, b):
                raise AssertionError("misaligned readings")
            probes.append(Probe(i, a, x, y))
        decisions.append(Decision(old, tuple(probes), high))
    return decisions, sorted(windows)


def replay(program, w, visits, backend="auto", west=16):
    if not w or visits < 1 or west < 1:
        raise ValueError("need positive visits and viewport with a live word")
    row = initial(program, w)
    while True:
        try:
            decisions, windows = observe(row, program, w, visits, west)
            break
        except OutOfView:
            west *= 2
    mode, readings = sample(row, [(t, site, 1) for t, site, _ in windows], backend)
    if readings != [str(value) for _, _, value in windows]:
        raise AssertionError("native replay disagrees")
    states = list(program.states(w, visits))
    index = displacement(program, w, row)
    for n, (d, (slot, tape)) in enumerate(zip(decisions, states[:-1], strict=True)):
        h = 1 << (len(row.data)-2+3*n)
        if d.state != Controls(h, h << (3*len(tape)), slot) or d.high != (tape[0] == "1"):
            raise AssertionError("wrong control widths or head value")
        for probe in d.probes:
            index += 1
            if probe.index != index or probe.offset != 1+h*(body(tape)+2):
                raise AssertionError("incorrect phase or skipped ray")
            if (probe.early != probe.late) != (probe == d.probes[-1]):
                raise AssertionError("false trigger")
    return mode, decisions


if __name__ == "__main__":
    for w in ("01", "10"):
        mode, data = replay(Program(("1", "0")), w, 3)
        for d in data:
            print(mode, w, d.probes[0].index, d.probes[-1], d.state, d.high)
