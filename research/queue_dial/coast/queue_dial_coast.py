"""One continuous one-cell trajectory, with external timing from two widths."""
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body
from research.flare.first.flare_first import bit, step
from research.general.orbits.orbits import cone, sample
from research.queue_dial.bearing.queue_dial_bearing import initial
from research.queue_dial.cursor.queue_dial_cursor import OutOfView
from research.queue_dial.gauge.queue_dial_gauge import Controls, push
from research.general.rule30.rule30 import Program


@dataclass(frozen=True)
class Decision:
    state: Controls
    start: int
    entry: int
    key: int
    high: bool
    samples: tuple

    @property
    def pauses(self):
        return self.entry-self.key


def observe(row, program, w, visits, west):
    x = step(int(cone(row, -west, len(row.data))[::-1], 2))
    clock = 1
    site = 0
    angle = 77
    log = []

    def advance(pause=False):
        nonlocal x, clock, site, angle
        x = step(x)
        clock += 1
        if pause:
            angle = (angle-1) % 143
        else:
            site += 1

    def sweep(width, repetitions):
        for _ in range(width*repetitions):
            advance()

    def sense():
        shift = west+site-clock
        if shift < 0:
            raise OutOfView
        value = (x >> shift) & 1
        log.append((clock, site, value))
        return value

    def find(width):
        # Each attempted pair costs eight laps. Only a failed comparison
        # changes the direction on the last tick of that round.
        for k in range(4*width):
            sweep(width, 4)
            a = sense()
            sweep(width, 2)
            b = sense()
            if a != b:
                return a == bit(angle), 8*k+6
            for _ in range(2*width-1):
                advance()
            advance(pause=True)
        raise AssertionError("no signal before end of search")

    h = 1 << (len(row.data)-2)
    sweep(h, h)
    sweep(h, 2)
    state = Controls(h, push(h, w, sweep), 0)
    decisions = []
    for _ in range(visits):
        if state.front == state.rear:
            break
        log.clear()
        start, entry = clock, site-clock
        h = state.front
        high, spent = find(h)
        decisions.append(Decision(state, start, entry, site-clock, high, tuple(log)))
        if len(decisions) == visits:
            break
        sweep(h, 63*h-spent)
        sweep(h, 8 if high else 10)
        rule = program.rules[state.slot] if high else ""
        state = Controls(8*h, push(state.rear, rule, sweep), (state.slot+1) % len(program.rules))
    return decisions


def replay(program, w, visits, backend="auto", west=16, diagnostic=False):
    if visits < 1 or not w or west < 1:
        raise ValueError("need a live word, positive visits and positive viewport")
    row = initial(program, w)
    while True:
        try:
            decisions = observe(row, program, w, visits, west)
            break
        except OutOfView:
            west *= 2
    known = [sample for d in decisions for sample in d.samples]
    mode, readings = sample(row, [(t, site, 1) for t, site, _ in known], backend)
    if readings != [str(value) for _, _, value in known]:
        raise AssertionError("native one-cell trace disagrees")
    expected = list(program.states(w, visits))
    for n, (d, (slot, tape)) in enumerate(zip(decisions, expected[:-1], strict=True)):
        h = 1 << (len(row.data)-2+3*n)
        if d.state != Controls(h, h << (3*len(tape)), slot):
            raise AssertionError("incorrect control widths")
        if (d.start, d.high) != (1+h*(body(tape)+2)+h*h, tape[0] == "1"):
            raise AssertionError("wrong launch or bit")
        if d.entry != (decisions[n-1].key if n else -1):
            raise AssertionError("discontinuous launch")
        if not 0 < d.pauses < 4*h or len(d.samples) != 2*(d.pauses+1):
            raise AssertionError("wrong number of pauses")
        for k, (date, site, _) in enumerate(d.samples):
            if date != d.start+h*(4+8*(k//2)+2*(k%2)) or site-date != d.entry-k//2:
                raise AssertionError("missed probe point")
        if diagnostic:
            windows = [(t, i, 1) for t, i, _ in d.samples]
            _, changed = sample(row, windows, mode, flip=(d.start, d.start+d.key))
            observed = [int(x) for x in changed]
            wanted = [v ^ int(i-t == d.key) for t, i, v in d.samples]
            if observed != wanted:
                raise AssertionError("diagnostic failed to reverse the final pair alone")
    return mode, decisions


if __name__ == "__main__":
    for rule, word in (("1", "1"), ("0", "1"), ("", "01"), ("", "10")):
        mode, data = replay(Program((rule,)), word, 2, diagnostic=True)
        print(mode, rule, word, [(d.start, d.key, d.pauses, d.high) for d in data])
