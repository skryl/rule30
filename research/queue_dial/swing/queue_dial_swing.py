"""The two-cursor observer with a fixed template and one transient signed marker."""
from itertools import cycle

from research.flare.first.flare_first import step
from research.general.orbits.orbits import cone, sample
from research.queue_dial.bearing.queue_dial_bearing import initial
from research.queue_dial.cursor.queue_dial_cursor import Read, OutOfView, observe as with_snapshots
from research.general.rule30.rule30 import Program


def observe(row, w, program, visits, low):
    base = x = step(int(cone(row, low, len(row.data))[::-1], 2))
    history = [x]
    writes = []

    def advance():
        nonlocal x
        x = step(x)
        history.append(x)

    def scan():
        if x == base:
            raise OutOfView
        return (x ^ base).bit_length()-1

    def wait(i, speed=0, marker=0):
        while True:
            advance()
            marker += speed
            if (x ^ base) >> i == 0:
                return marker

    def push(rear, word):
        for bit in word:
            marker = wait(rear, 1)
            a = scan()
            marker = wait(rear, -1, marker)
            b = scan()
            wait(rear)
            c = scan()
            wait(rear)
            d = scan()
            writes.append((marker, tuple(k+low for k in (a, b, c, d))))
            if bit == "1":
                wait(rear)
                wait(rear)
            if marker > 0:
                raise AssertionError("marker overshoot")
            while marker:
                advance()
                marker += 1
            rear = min(a, b, c, d)
        return rear

    advance()
    front = scan()
    for _ in range(len(row.data)-3):
        wait(front)
        front = scan()
    wait(front)
    wait(front)
    rear = push(front, w)
    reads = []
    for rule in cycle(program.rules):
        if front == rear or len(reads) == visits:
            break
        start = len(history)
        for _ in range(4):
            wait(front)
        a = scan()
        wait(front)
        wait(front)
        b = scan()
        reads.append(Read(start, front+low, rear+low, a+low, b+low, len(history)))
        front = min(a, b)
        wait(front)
        if a < b:
            rear = push(rear, rule)
    return history, reads, front == rear, writes


def replay(program, w, visits, backend="auto", west=16):
    """The finite log is consulted only after the online observation has ended."""
    if visits < 1 or west < 1:
        raise ValueError("need positive visit and viewport sizes")
    row = initial(program, w)
    while True:
        try:
            history, reads, empty, writes = observe(row, w, program, visits, -west)
            break
        except OutOfView:
            west *= 2
    if with_snapshots(row, w, program, visits, -west) != (history, reads, empty):
        raise AssertionError("deviation from the snapshot schedule")
    mode, data = sample(row, ((t, t-west, west+len(row.data))
                              for t in range(1, len(history)+1)), backend)
    if history != [int(bits[::-1], 2) for bits in data]:
        raise AssertionError("native row differs from fixed-template history")
    return mode, reads, empty, writes


if __name__ == "__main__":
    for rule, w, visits in (("1", "1", 2), ("0", "1", 2), ("", "010", 4), ("1", "01", 2)):
        print(rule, w, *replay(Program((rule,)), w, visits))
