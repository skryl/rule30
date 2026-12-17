"""A fixed alarm for cyclic tag programs with phase-aligned writes."""

from argparse import ArgumentParser
from collections import deque

from research.compass_queue.flare.compass_queue_flare import bit
from research.flare.intercept.flare_intercept import WEST, STEP, PERIOD, clocks
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


def table(program):
    if not program or any(len(binary(a)) % len(program) for a in program):
        raise ValueError("each appendant length must be divisible by the positive period")
    return tuple(program)


def mask(program, n):
    """All phases that can sustain a lineage. This does not inspect the word."""
    rules = table(program)
    m = len(rules)
    live = [True]*m
    for _ in range(m):
        live = [any(b == "1" and live[(n+j) % m] for j, b in enumerate(a))
                for a in rules]
    return tuple(live)


def allot(program, n):
    volume = sum(map(len, table(program)))
    scale = 1
    for _ in program:
        scale = 1 + volume*scale
    return n*scale


def point(k):
    return 21 + STEP*k


def positions(program, n):
    sites = mask(program, n)
    last = point(allot(program, n))
    return [point(i)+107 if sites[i % len(sites)] else last+20+i
            for i in range(n)]


def encode(program, word):
    n = len(binary(word))
    k = allot(program, n)
    field = [bit(59+i) for i in range(STEP*k+20)]
    field[STEP*k] = "1"
    field.extend("0"*n)
    field.extend(str((d % 2) ^ (d == n+2)) for d in range(n+2, 0, -1))
    field.append("1")
    for site, b in zip(positions(program, n), word):
        if field[site-21] != "0":
            raise AssertionError("occupied pin")
        field[site-21] = b
    return Row("".join(field), 21, WEST, "0")


def restore(program, tip, strip):
    """Given a suffix ending at the last high, retrieve word and elapsed ticks."""
    cells = bytearray(int(b) for b in reversed(binary(strip)))
    if not cells or cells[0] != 1:
        raise ValueError("expected a marked tip")
    n = next((d-2 for d in range(2, len(cells)) if cells[d] == cells[d-1]), None)
    if n is None:
        raise ValueError("missing delimiter")
    end = point(allot(program, n)) + 22 + 2*n
    t = tip-end
    sites = positions(program, n)
    if t < 0 or any(end-i >= len(cells) for i in sites):
        raise ValueError("insufficient suffix or inconsistent endpoint")
    cells = cells[:1+max((end-i for i in sites), default=0)]
    for _ in range(t):
        for d in range(1, len(cells)):
            cells[d] ^= cells[d-1] | (cells[d-2] if d > 1 else 0)
    return "".join(str(cells[end-i]) for i in sites), t


def source(program, word, steps):
    """Independent literal queue simulation for finite comparisons."""
    tape = deque(binary(word))
    for j in range(steps):
        if not tape:
            return j, ""
        if tape.popleft() == "1":
            tape.extend(program[j % len(program)])
    return (None if tape else steps), "".join(tape)


def replay(program, word, backend="auto"):
    row = encode(program, word)
    k = allot(program, len(word))
    date = PERIOD*k+39
    engine, (pin,) = sample(row, [(0, point(k), 1)], backend)
    if pin != "1":
        raise AssertionError("missing pulse")
    seen = clocks(row, date+1, backend)
    stop, _ = source(program, word, k)
    expected = (date, date+1) if stop is not None else (None, None)
    if seen != expected:
        raise AssertionError((seen, expected))
    return engine, stop, seen


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word", nargs="?", default="01")
    parser.add_argument("--rules", default=",0101", help="comma-separated binary appendants")
    args = parser.parse_args()
    rules = args.rules.split(",")
    print("periodic mask", mask(rules, len(args.word)))
    print("sites", positions(rules, len(args.word)))
    print("backend, first empty within bound, first 00 and 0011", replay(rules, args.word))
