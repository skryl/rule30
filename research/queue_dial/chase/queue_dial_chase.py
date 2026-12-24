"""Read a generated queue head with one continuous probe on a literal Rule 30 orbit."""
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body
from research.flare.first.flare_first import bit, step
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program
from research.queue_dial.bearing.queue_dial_bearing import initial
from research.queue_dial.cursor.queue_dial_cursor import OutOfView
from research.queue_dial.gauge.queue_dial_gauge import Controls, push


@dataclass(frozen=True)
class Contact:
    controls: Controls
    start: int
    pair: int
    stop: int
    side: int
    echo: int
    high: bool


def phase(z, t):
    """Right-hand cell in the high bit."""
    p = 77 - 2*z + 38*t
    return bit(p) << 1 | bit(p-1)


def follow(h, z, read_pair, read_cell, advance):
    """z represents the position of the only probe.

    After release the comparison needs only a rotating phase, a side
    flag and the usual width sweeps. The approach and hold together
    last exactly four widths, independently of the stopping time.
    """
    side = None
    p = 77 - 2*(z % 143)
    for _ in range(4*h):
        if side is None:
            changed = read_pair(z) ^ ((bit(p) << 1) | bit(p-1))
            if changed:
                side = int(changed == 1)
            else:
                z += 1
                p = (p+38) % 143
        advance()
    if side is None:
        raise AssertionError("the first discrepancy was outside the budget")
    high = read_cell(z, side) == bit(77 - 2*(z % 143) - side)
    return high, z, side


def observe(row, program, w, visits, west):
    x = step(int(cone(row, -west, len(row.data))[::-1], 2))
    t = 1
    samples = []
    decisions = []

    def read(z, side, width):
        left = -1-2*z-side
        if west+left < 0:
            raise OutOfView
        value = x >> (west+left) & ((1 << width)-1)
        samples.append((t, t+left, width, f"{value:0{width}b}"[::-1]))
        return value

    def advance():
        nonlocal x, t
        x = step(x)
        t += 1

    def sweep(width, count):
        nonlocal x, t
        for _ in range(width*count):
            x = step(x)
        t += width*count

    h = 1 << (len(row.data)-2)
    sweep(h, 2)
    state = Controls(h, push(h, w, sweep), 0)
    z = 0
    for _ in range(visits):
        if state.front == state.rear:
            break
        start = t
        sweep(state.front, 4)
        high, stop, side = follow(state.front, z, lambda a: read(a, 1, 2),
                                  lambda a, s: read(a, s, 1), advance)
        decisions.append(Contact(state, start, z, stop, side, t, high))
        if not high:
            sweep(state.front, 2)
        word = program.rules[state.slot] if high else ""
        rear = push(state.rear, word, sweep)
        state = Controls(state.front*8, rear, (state.slot+1) % len(program.rules))
        z = stop
    return decisions, samples, state, t


def replay(program, w, visits, backend="auto", west=32):
    """Check every physical sample and independently replay the tag commands."""
    if not w or visits < 1 or west < 1:
        raise ValueError("expected a live word, positive visits and positive viewport")
    row = initial(program, w)
    while True:
        try:
            decisions, samples, final, clock = observe(row, program, w, visits, west)
            break
        except OutOfView:
            west *= 2
    mode, bits = sample(row, [(t, i, size) for t, i, size, _ in samples], backend)
    if bits != [text for _, _, _, text in samples]:
        raise AssertionError("incorrect physical sample")
    expected = list(program.states(w, visits))
    z = 0
    for n, (d, (slot, tape)) in enumerate(zip(decisions, expected[:-1], strict=True)):
        h = 1 << (len(row.data)-2+3*n)
        start = 1+h*(body(tape)+2)
        if d.controls != Controls(h, h << (3*len(tape)), slot):
            raise AssertionError("widths or phase disagree")
        if d.start != start or d.high != (tape[0] == "1") or d.pair != z:
            raise AssertionError("incorrect date, decision or pair")
        if d.echo != start+8*h or not z <= d.stop < z+4*h:
            raise AssertionError("echo time or displacement disagrees")
        z = d.stop
    slot, tape = expected[-1]
    h = 1 << (len(row.data)-2+3*len(decisions))
    if final != Controls(h, h << (3*len(tape)), slot) or clock != 1+h*(body(tape)+2):
        raise AssertionError("final boundary disagrees")
    return mode, decisions, len(samples), final.front == final.rear


if __name__ == "__main__":
    for rules, w in [(("",), "00"), (("1", "0"), "01"), (("1", "0"), "10")]:
        print(rules, w, *replay(Program(rules), w, 3))
