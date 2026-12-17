"""A two-width reader. The only orbit queries are two scans against the same west."""
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import body
from research.flare.first.flare_first import bit, step
from research.general.orbits.orbits import cone, sample
from research.queue_dial.bearing.queue_dial_bearing import initial
from research.queue_dial.cursor.queue_dial_cursor import OutOfView
from research.general.rule30.rule30 import Program


@dataclass(frozen=True)
class Controls:
    front: int
    rear: int
    slot: int


@dataclass(frozen=True)
class Decision:
    controls: Controls
    four: int
    six: int
    a: int
    b: int

    @property
    def high(self):
        return self.a < self.b


def push(rear, word, sweep):
    for b in word:
        sweep(rear, 6 if b == "1" else 4)
        rear *= 8
    return rear


def command(program, state, sweep, scan):
    """The receiver does not see the wall clock, origin, input or prior transcript."""
    sweep(state.front, 4)
    a = scan()
    sweep(state.front, 2)
    b = scan()
    sweep(state.front, 2 if a < b else 4)
    word = program.rules[state.slot] if a < b else ""
    return Controls(state.front*8, push(state.rear, word, sweep), (state.slot+1) % len(program.rules))


def rail(west):
    return sum(bit(78+i) << (west+i) for i in range(-west, 0))


def observe(row, program, w, visits, west):
    mask = (1 << west)-1
    reference = rail(west)
    x = step(int(cone(row, -west, len(row.data))[::-1], 2))
    clock = 1
    scans = []
    if x & mask != reference:
        raise AssertionError("unexpected initial west")

    def sweep(width, repetitions):
        nonlocal x, clock
        for _ in range(repetitions):
            for _ in range(width):
                x = step(x)
            clock += width

    def scan():
        image = x & mask
        if image == reference:
            raise OutOfView
        site = (image ^ reference).bit_length()-1-west
        scans.append((clock, image, site))
        return site

    h = 1 << (len(row.data)-2)
    sweep(h, 2)
    state = Controls(h, push(h, w, sweep), 0)
    decisions = []
    for _ in range(visits):
        if state.front == state.rear:
            break
        old = state
        state = command(program, state, sweep, scan)
        (t, _, a), (u, _, b) = scans[-2:]
        decisions.append(Decision(old, t, u, a, b))
    return decisions, scans, state


def replay(program, w, visits, backend="auto", west=16, diagnostic=False):
    if not w or visits < 1 or west < 1:
        raise ValueError("need positive visits and viewport with a live word")
    row = initial(program, w)
    while True:
        try:
            decisions, scans, final = observe(row, program, w, visits, west)
            break
        except OutOfView:
            west *= 2
    windows = [(t, t-west, west) for t, _, _ in scans]
    mode, data = sample(row, windows, backend)
    if [int(bits[::-1], 2) for bits in data] != [x for _, x, _ in scans]:
        raise AssertionError("native west disagrees")
    expected = list(program.states(w, visits))
    if (final.front == final.rear) != (expected[-1][1] == ""):
        raise AssertionError("empty test disagrees")
    for n, (d, (slot, tape)) in enumerate(zip(decisions, expected[:-1], strict=True)):
        h = 1 << (len(row.data)-2+3*n)
        start = 1+h*(body(tape)+2)
        if d.controls != Controls(h, h << (3*len(tape)), slot):
            raise AssertionError("boundary controls disagree")
        if (d.four, d.six, d.high) != (start+4*h, start+6*h, tape[0] == "1"):
            raise AssertionError("scan decision or dates disagree")
        if diagnostic:
            # The runner applies the flip after the first sample. For a flip
            # before that sample only the observed seam bit also changes.
            _, (x, y) = sample(row, windows[2*n:2*n+2], mode, flip=(d.four, d.four-1))
            a = (int(x[::-1], 2) ^ rail(west)).bit_length()-1-west
            b = (int(y[::-1], 2) ^ rail(west)).bit_length()-1-west
            before = (int(x[::-1], 2) ^ rail(west) ^ (1 << (west-1))).bit_length()-1-west
            if not (a < b == before == -1):
                raise AssertionError("incorrect diagnostic override")
    return mode, decisions


if __name__ == "__main__":
    for w in ("01", "10"):
        print(w, *replay(Program(("1", "0")), w, 3))
    for w in ("0", "1"):
        print(w, *replay(Program(("",)), w, 1, diagnostic=True))
