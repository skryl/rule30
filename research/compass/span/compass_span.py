"""Find each next queue launch from the two ends of the present row.

The measurements are external. An alarm is sampled at launches only.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview import compass_queue as queue
from research.compass.ring import compass_ring as ring
from research.compass.shuttle.compass_shuttle import bank
from research.compass.tally.compass_tally import Board
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Program, binary


def width(row, bound):
    """Distance from the first one to ray −2 given any sufficient left bound."""
    if bound < 3 or row.left != "0" or -bound > row.start:
        raise ValueError("need a bound covering the finite patch and a blank left tail")
    left = cone(row, -bound, -2).find("1")
    if left < 0:
        raise ValueError("no left edge below ray −2")
    return bound-left-2


def measure(span, period):
    """Low and high powers used by the two probes and the return station."""
    if period < 1 or span < 2*period or span % (2*period):
        raise ValueError("misaligned width")
    n = span//(2*period)
    return (n & -n).bit_length()-1, 1 << ((span-1).bit_length()-1)


def decode(layout, program, span):
    """Read the phase and complete tape, given a valid launch or its first strobe interval."""
    if layout == "queue":
        period, block = Board(0, queue.header(program)).P, 3
    elif layout == "ring" and len(program.rules) == 3:
        period, block = ring.P, 4
    else:
        raise ValueError("invalid layout or program")
    n = span//(2*period)
    if n < 1:
        raise ValueError("width too small")
    k = (n & -n).bit_length()-1
    value = (n >> k)-1
    bits = []
    if layout == "queue":
        while value:
            bits.append("1" if value % 8 == 6 else "0")
            value //= 8
    else:
        while value > 12:
            bits.append("1" if value % 13 == 9 else "0")
            value //= 16
    return k//block % len(program.rules), "".join(bits)


def before(program, mark, successor):
    """Invert a step known to have consumed a marked one."""
    emitted = program.rules[mark]
    if not binary(successor).endswith(emitted):
        raise ValueError("successor missing the marked appendant")
    return "1"+successor[:len(successor)-len(emitted)]


@dataclass(frozen=True)
class Report:
    start: int
    width: int
    address: int
    bit: str | None
    popped: int
    end: int
    alarm: bool


def binary_step(reader, span, mark):
    t = reader.tick
    q = reader.board()
    j, leading = measure(span, q.P)
    unit = q.P << j
    if reader.ray(q, t+unit, j+1) == "0":
        bit, pop = "1", t+unit
    elif reader.ray(q, t+3*unit, j+2) == "0":
        bit, pop = "0", t+3*unit
    else:
        return Report(t, span, j, None, t, t, False)
    phase, size = j//3 % reader.size, reader.length//reader.size
    entry = q.data[phase*size:(phase+1)*size]
    delta = leading*2*int(entry[::-1], 2) if bit == "1" else 0
    return Report(t, span, j, bit, pop, pop+delta, bit == "1" and phase == mark)


def hex_step(reader, span, mark):
    t = reader.tick
    k, leading = measure(span, ring.P)
    j = k//4
    if reader.window(t, 2) == "1":
        return Report(t, span, j, None, t, t, False)
    bit = reader.window(t, 142)
    active = [reader.window(t, i) == "1" for i in ring.LINES]
    unit = ring.P << k
    a = 1 if bit == "1" else 3
    if reader.window(t+unit*a, -ring.distance(k+1)) == "1":
        a += 2
        if reader.window(t+unit*a, -ring.distance(k+2)) == "1":
            a += 4
    pop = t+unit*a
    entry = reader.table[active.index(True)] if any(active) else None
    count = 0
    if entry is not None:
        fresh, reverse = entry
        count = 8*fresh if reader.window(pop, 2) == "1" else reverse
    return Report(t, span, j, bit, pop, pop+(leading//128)*count, active[mark])


def check(layout, program, word, mark, reports):
    """Compare all observation times with a separate source run and both encoders."""
    if layout == "queue":
        period = Board(0, queue.header(program)).P
        launch = lambda i, w: period*queue.launch(3*i, w)
    else:
        launch = lambda i, w: ring.P*ring.launch(i, w)
    origin = launch(0, word)
    states = list(program.states(word, len(reports)))
    if len(reports) > len(states):
        raise AssertionError("advanced after emptiness")
    for i, event in enumerate(reports):
        phase, w = states[i]
        now = launch(i, w)
        pop = launch(i+1, w[1:]) if w else now
        end = launch(i+1, states[i+1][1]) if w else now
        want = Report(now-origin, 2*now, i*3 if layout == "queue" else i,
                      w[:1] or None, pop-origin, end-origin, w[:1] == "1" and phase == mark)
        if event != want:
            raise AssertionError((event, want))
        if decode(layout, program, event.width) != (phase, w):
            raise AssertionError("launch readout failed")
        if event.alarm:
            _, successor = decode(layout, program, 2*end)
            if before(program, mark, successor) != w:
                raise AssertionError("incorrect pre-mark tape")


def replay(layout, program, word, steps=1, mark=0, backend="auto", padding=0, strip=128):
    """Read raw taps and replay every observation independently, without edits.

    The left edge moves left at speed one, so its distance in the moving
    frame increases by two per tick. Its starting position is measured once.
    """
    if steps < 1 or padding < 0 or not 0 <= mark < len(program.rules):
        raise ValueError("invalid number of steps, padding or mark")
    binary(word)
    if layout == "queue":
        row = queue.encode(program, word, backend)
        reader = queue.Observer(row, len(program.rules), len(queue.header(program)))
        step = binary_step
    elif layout == "ring":
        row = ring.encode(word, backend)
        reader = ring.Observer(row, bank(program), strip)
        step = hex_step
    else:
        raise ValueError("unknown layout")
    start = width(row, padding-row.start)
    events = []
    for _ in range(steps):
        event = step(reader, start+2*reader.tick, mark)
        events.append(event)
        if event.bit is None:
            break
        reader.tick = event.end
    check(layout, program, word, mark, events)
    if layout == "queue":
        device = reader.verify(backend)
    else:
        device = ring.verify(row, reader.samples, strip, backend)
    return device, events


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("layout", choices=("queue", "ring"))
    parser.add_argument("rules", help="comma-separated appendants")
    parser.add_argument("word")
    parser.add_argument("--steps", type=int, default=1)
    parser.add_argument("--mark", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    name, result = replay(args.layout, Program(tuple(args.rules.split(","))),
                          args.word, args.steps, args.mark, args.backend)
    print(name)
    for report in result:
        print(report)
