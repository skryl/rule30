"""A public path with a mask physically restored only after each head comparison."""
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body
from research.flare.first.flare_first import step
from research.general.orbits.orbits import cone, sample
from research.queue_dial.cursor.queue_dial_cursor import OutOfView
from research.queue_dial.gauge.queue_dial_gauge import Controls, push
from research.queue_dial.glide.queue_dial_glide import Probe, block, hop, lag
from research.general.rule30.rule30 import Program, Row


def sky(i):
    return int((4+i) % 6 >= 3)


def initial(w):
    return Row(w+"01", -9*int(w[0]), "".join(str(sky(-1-i)) for i in range(6)))


def hide(word, mask):
    return "".join(str(int(b) ^ mask) for b in word)


def displacement(program, w):
    return 6*(1+(len(w)+2+3*len(w)+3*max(map(len, program.rules))+10)//6)


@dataclass(frozen=True)
class Decision:
    state: Controls
    probes: tuple[Probe, ...]
    high: bool
    marker: int


def receiver(program, t, state, sense):
    """Read head without the mask, then recover the mask from the next boundary."""
    h = state.front
    probes = []
    while True:
        j = lag(t)
        a = sense(t+4*h)
        b = sense(t+6*h)
        probes.append(Probe(j, t-block(j), a, b))
        if a != b:
            high = a == sky(-j)
            break
        t = hop(t)
    if not t+6*h < block(j+1) < hop(t):
        raise AssertionError("bad time order")
    marker = sense(block(j+1))
    mask = marker ^ sky(-j-1)
    t = hop(t)+h*(8 if high ^ mask else 10)

    def sweep(width, count):
        nonlocal t
        t += width*count

    word = program.rules[state.slot] if high else ""
    r = push(state.rear, hide(word, mask), sweep)
    return (t, Controls(8*h, r, (state.slot+1) % len(program.rules)),
            Decision(state, tuple(probes), high, marker))


def observe(row, program, w, visits, west):
    z = displacement(program, w)
    base = int(cone(row, -west, len(row.data))[::-1], 2)
    current = base
    clock = 0
    windows = []
    decisions = []

    def sense(t):
        nonlocal clock, current
        index = lag(t)
        d = index-z
        if d > west:
            raise OutOfView
        # Mirror.Budget removes only the public block origin.
        reduced = t-block(index)
        if d < 1 or index*index < len(row.data)+d:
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
        return value

    h = 1 << len(row.data)
    t = block(z+1)+2*h

    def sweep(width, count):
        nonlocal t
        t += width*count

    state = Controls(h, push(h, hide(w, int(w[0])), sweep), 0)
    for _ in range(visits):
        if state.front == state.rear:
            break
        cache = {0: base}
        t, state, decision = receiver(program, t, state, sense)
        decisions.append(decision)
    return decisions, sorted(windows)


def replay(program, w, visits, backend="auto", west=16):
    if not w or visits < 1 or west < 1:
        raise ValueError("need positive visits and viewport with a live word")
    row = initial(w)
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
    index = displacement(program, w)
    for n, (d, (slot, tape)) in enumerate(zip(decisions, states[:-1], strict=True)):
        h = 1 << (len(row.data)+3*n)
        if d.state != Controls(h, h << (3*len(tape)), slot) or d.high != (tape[0] == "1"):
            raise AssertionError("wrong control widths or head value")
        for probe in d.probes:
            index += 1
            if probe.index != index or probe.offset != h*(body(hide(tape, int(w[0])))+2):
                raise AssertionError("incorrect phase or skipped ray")
            if (probe.early != probe.late) != (probe == d.probes[-1]):
                raise AssertionError("false trigger")
        if d.marker ^ sky(-index-1) != int(w[0]):
            raise AssertionError("wrong recovered mask")
    return mode, decisions


if __name__ == "__main__":
    for w in ("01", "10"):
        mode, data = replay(Program(("11", "00")), w, 3)
        for d in data:
            print(mode, w, d.probes[0].index, d.probes[-1], d.state, d.high, d.marker)
