"""All moving reports share a Flare angle on one literal row."""
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import header, launch
from research.flare.first.flare_first import bit, step
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Program, Row


@dataclass(frozen=True)
class Visit:
    ray: int
    bias: int
    retry: int
    tick: int
    site: int
    head: int


def initial(program, w):
    left = "".join(str(bit(37-i)) for i in range(143))
    return Row("10"+w+header(program)+"1", 0, left)


def calibrate(row, n):
    period = 1 << (len(row.data)-2)
    half = period << (3*n+1)
    # Widen the exact moving suffix until the rightmost change is visible.
    size = 16
    while True:
        raw = int(cone(row, -size, len(row.data))[::-1], 2)
        start = now = step(raw)
        for _ in range(half):
            now = step(now)
        if now != start:
            tap = (now ^ start).bit_length()-1
            return period, tap-size, start >> tap & 1
        size *= 2
        if size > 2*(198+143*half):
            raise AssertionError("no witness within bound")


def calendar(row, n, tape, r=200):
    if n < 0 or r < 0 or not tape:
        raise ValueError("need a live command and nonnegative retry")
    p, i, bias = calibrate(row, n)
    age = launch(3*n, tape)+((3+2*bias) << (3*n))
    unit = p << (3*n+3)
    phase = 118*(54-i) % 143
    base = p*age+1
    k = r+(phase-base-unit*r)*pow(unit, -1, 143) % 143
    t = base+unit*k
    x = i+t
    if (38+x+39*t) % 143 != 92 or (r >= 200 and not t < 2*x < 2*t):
        raise AssertionError("misaligned report")
    return Visit(i, bias, k, t, x, int(tape[0]))


def replay(program, w, commands=2, r=200, backend="auto"):
    """Raw moving samples on one row. The appointment computation stays external."""
    row = initial(program, w)
    tape = w
    visits = []
    for n in range(commands):
        visits.append(calendar(row, n, tape, r))
        tape = tape[1:]+(program.rules[n % len(program.rules)] if tape[0] == "1" else "")
    mode, readings = sample(row, sorted((v.tick, v.site, 1) for v in visits), backend)
    if readings != [str(v.head) for v in sorted(visits, key=lambda v: v.tick)]:
        raise AssertionError("native mismatch")
    return mode, visits


if __name__ == "__main__":
    for rules, word in [(("",), "01"), (("",), "10"), (("1",), "1")]:
        print(rules, word, *replay(Program(rules), word))
