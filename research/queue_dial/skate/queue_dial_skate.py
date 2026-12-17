"""Read a moving queue using two consecutive westbound two-cell probes."""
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
    controls: Controls
    launch: int
    first: int
    second: int

    @property
    def high(self):
        return self.first > self.second


def phase(t):
    """Right cell first. The trajectory is periodic independently of the job."""
    return bit(77+38*t) << 1 | bit(76+38*t)


def observe(row, program, w, visits, west):
    x = step(int(cone(row, -west, len(row.data))[::-1], 2))
    clock = 1
    log = []

    def advance():
        nonlocal x, clock
        x = step(x)
        clock += 1

    def sweep(width, repetitions):
        for _ in range(repetitions):
            for _ in range(width):
                advance()

    def skate(width):
        for t in range(2*width):
            offset = -2-2*t
            if west+offset < 0:
                raise OutOfView
            pair = x >> (west+offset) & 3
            log.append((clock, clock+offset, f"{pair:02b}"[::-1]))
            changed = pair ^ phase(t)
            if changed:
                score = 2*t+int(changed == 1)
                for _ in range(2*width-t):
                    advance()
                return score
            advance()
        return 4*width

    decisions = []
    h = 1 << (len(row.data)-2)
    sweep(h, 2)
    state = Controls(h, push(h, w, sweep), 0)
    for _ in range(visits):
        if state.front == state.rear:
            break
        sweep(state.front, 4)
        launch = clock
        a = skate(state.front)
        b = skate(state.front)
        decisions.append(Decision(state, launch, a, b))
        if len(decisions) == visits:
            break
        rear = state.rear
        if a > b:
            rear = push(rear, program.rules[state.slot], sweep)
        else:
            sweep(state.front, 2)
        state = Controls(8*state.front, rear, (state.slot+1) % len(program.rules))
    return decisions, log


def replay(program, w, visits, backend="auto", west=16, diagnostic=False):
    if visits < 1 or not w or west < 1:
        raise ValueError("need a live word, positive visits and positive viewport")
    row = initial(program, w)
    while True:
        try:
            decisions, log = observe(row, program, w, visits, west)
            break
        except OutOfView:
            west *= 2
    windows = [(t, i, 2) for t, i, _ in log]
    mode, data = sample(row, windows, backend)
    if data != [bits for _, _, bits in log]:
        raise AssertionError("native probe trace mismatch")
    expected = list(program.states(w, visits))
    for n, (d, (slot, tape)) in enumerate(zip(decisions, expected[:-1], strict=True)):
        h = 1 << (len(row.data)-2+3*n)
        date = 1+h*(body(tape)+6)
        if (d.launch, d.high) != (date, tape[0] == "1") or d.controls.slot != slot:
            raise AssertionError("incorrect local read or launch")
        if d.first == d.second or min(d.first, d.second) >= 4*h:
            raise AssertionError("did not see nearer mismatch")
        if diagnostic:
            # Sample before the intervention, then again on the other sweep.
            seam = [(t, t-1, 1) for t in (date, date+2*h)]
            _, (a, b) = sample(row, seam, mode, flip=(date, date-1))
            if int(a) != bit(77) or int(b) == bit(77) or d.first == 0:
                raise AssertionError("expected the second probe to fire immediately")
    return mode, decisions, len(log)


if __name__ == "__main__":
    for w in ("01", "10"):
        print(w, *replay(Program(("1", "0")), w, 3))
    for w in ("00", "1"):
        print(w, *replay(Program(("",)), w, 2, diagnostic=True))
