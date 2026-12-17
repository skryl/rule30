"""Two physical cursors. Comparisons are external and never change a Rule 30 cell."""
from dataclasses import dataclass
from itertools import cycle

from research.compass_queue.overview.compass_queue import body
from research.flare.first.flare_first import step
from research.general.orbits.orbits import cone, sample
from research.queue_dial.bearing.queue_dial_bearing import initial
from research.general.rule30.rule30 import Program


@dataclass(frozen=True)
class Read:
    start: int
    front: int
    rear: int
    a: int
    b: int
    decision: int

    @property
    def high(self):
        return self.a < self.b


class OutOfView(Exception):
    """The finite replay needs more of the periodic west."""


def observe(row, w, program, visits, low):
    # All coordinates during the run are relative to the west of the viewport.
    x = base = step(int(cone(row, low, len(row.data))[::-1], 2))
    history = [x]

    def advance():
        nonlocal x
        x = step(x)
        history.append(x)

    def seek(target):
        mismatch = x ^ target
        if not mismatch:
            raise OutOfView
        return mismatch.bit_length()-1

    def wait(cursor, target, repeat=1):
        for _ in range(repeat):
            advance()
            while (x ^ target) >> cursor:
                advance()

    def push(rear, word):
        for symbol in word:
            saved = x
            wait(rear, saved, 4)
            new_rear = seek(saved)
            if symbol == "1":
                wait(rear, saved, 2)
            rear = new_rear
        return rear

    advance()
    front = seek(base)
    for _ in range(len(row.data)-3):
        wait(front, base)
        front = seek(base)
    wait(front, base, 2)
    rear = push(front, w)
    reads = []
    for rule in cycle(program.rules):
        if front == rear or len(reads) == visits:
            break
        start = len(history)
        wait(front, base, 4)
        a = seek(base)
        wait(front, base, 2)
        b = seek(base)
        reads.append(Read(start, front+low, rear+low, a+low, b+low, len(history)))
        front = min(a, b)
        wait(front, base)
        if a < b:
            rear = push(rear, rule)
    return history, reads, front == rear


def replay(program, w, visits, backend="auto", west=16):
    """Obtain an untimed transcript, then independently check every physical tick."""
    if visits < 1 or west < 1:
        raise ValueError("need positive visit and viewport sizes")
    row = initial(program, w)
    while True:
        try:
            history, reads, empty = observe(row, w, program, visits, -west)
            break
        except OutOfView:
            west *= 2
    width = west+len(row.data)
    windows = [(t, t-west, width) for t in range(1, len(history)+1)]
    mode, values = sample(row, windows, backend)
    if history != [int(bits[::-1], 2) for bits in values]:
        raise AssertionError("native row differs from online history")

    # No source state or duration enters the online observation above.
    expected = list(program.states(w, visits))
    if len(reads) != len(expected)-1 or empty != (expected[-1][1] == ""):
        raise AssertionError("wrong empty test")
    for n, (y, (_, tape)) in enumerate(zip(reads, expected[:-1], strict=True)):
        level = len(row.data)-2+3*n
        start = 1+((body(tape)+2) << level)
        if (start, start+(6 << level), tape[0] == "1") != (y.start, y.decision, y.high):
            raise AssertionError("wrong physical read")
        if not y.rear <= min(y.a, y.b) < max(y.a, y.b) < y.front:
            raise AssertionError("scans left the active interval")
        if n and min(reads[n-1].a, reads[n-1].b) != y.front:
            raise AssertionError("lost front cursor")
    return mode, reads, empty


if __name__ == "__main__":
    for rule, w, visits in (("1", "1", 2), ("0", "1", 2), ("", "010", 4), ("1", "01", 2)):
        print(rule, w, *replay(Program((rule,)), w, visits))
