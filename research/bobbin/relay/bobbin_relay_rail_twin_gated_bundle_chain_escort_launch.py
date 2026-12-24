"""Stationary launch words and single-turn clock paths.

The native replay uses a two-sided periodic extension of the western stock.
It tests the command prefix alone. The arithmetic route checks below use
independently generated clock lows and do not replay an infinite simulation.
"""

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort import (
    View, ZERO, beat, jump, periodic, plus,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


PHASES = (3, 17, 31, 15, 14, 28, 57, 56, 130, 54, 23, 7, 6, 65, 19)


def probe(distance):
    if distance < 0:
        raise ValueError("negative distance")
    t = distance+PHASES[distance%15]-3
    if t%15:
        raise RuntimeError("wrong pulse phase")
    return t, 408, 1


def key(g, d, read):
    """Decode using only the stationary launch site."""
    if not 2 <= d <= g:
        raise ValueError("invalid dimensions")

    def find(base, step, stop, target):
        for j in range(stop):
            p = probe(base+step*j)
            if p[0] > 113000*g:
                raise ValueError("query beyond the program window")
            if read(p) == target:
                return j
        raise ValueError("incomplete program word")

    opcode = find(0, 21796, g, 1)
    if not opcode:
        return None
    z = find(45279*g, 1687, g+1, 0)
    w = find(90558*g, 21796, g, 1)
    a = opcode-1
    if a == 0 or z == 0 or w == 0 or (z-1)%a or (w-1)%d:
        raise ValueError("invalid live fields")
    return (z-1)//a, a, (w-1)//d+1


def point(g, d, i, n):
    return beat(g, (d-1)*i+n, ((5*g-1)*(d-1)+1)*i+(5*g-2)*n)


def flight(g, d, info):
    residue, a, b = info
    rest = View(113000*g, 113000*g)
    at = plus(rest, jump(rest, point(g, d, residue, b)))
    step = point(g, d, d, a)
    while True:
        yield at
        at = plus(at, step)


def clock(g, d):
    """First low on the scan. All later endpoints are return candidates."""
    step = point(g, d, 1, 0)
    at = plus(ZERO, View(step.time, step.rays-8702))
    while (yield at):
        at = plus(at, step)
    step = point(g, d, 0, 1)
    at = plus(at, View(step.time, step.rays+8702))
    while True:
        yield at
        at = plus(at, step)


def check_paths(g, d, i, a, b):
    """Check the unique contact using synthetic high and low samples."""
    q, r = divmod(i, d)
    n = q*a+b
    x = clock(g, d)
    p = next(x)
    for _ in range(1, i):
        p = x.send(1)
    p = x.send(0)
    y = flight(g, d, (r, a, b))
    u = next(y)
    steps = 0
    while p != u:
        if steps > n+q:
            raise RuntimeError("no contact")
        if p.time <= u.time:
            p = next(x)
        else:
            u = next(y)
        steps += 1
    if p != point(g, d, i, n):
        raise RuntimeError("incorrect contact")
    return p


def stock(g, lines):
    """Place each frame over the common pin in turn."""
    d = len(lines)
    left = periodic(g, lines, 0).left
    if len(left) != 181116*g*d:
        raise ValueError("unbalanced frame period")
    right = left[::-1]
    for r, line in enumerate(lines):
        row = Row("", 408+8702+181116*g*r, left, right)
        cells = {}

        def predict(p):
            cells[p] = row[408-p[0]]
            return cells[p]

        result = key(g, d, predict)
        expected = (r, *line) if line is not None else None
        if result != expected or list(cells) != sorted(cells):
            raise RuntimeError("invalid stock positions or sample order")
        yield row, cells, result


def replay(g, lines, backend="auto"):
    """Replay each stationary window on the exact two-sided periodic extension."""
    for row, cells, result in stock(g, lines):
        name, samples = sample(row, list(cells), backend)
        observed = {p: int(v) for p, v in zip(cells, samples)}
        if cells != observed:
            raise RuntimeError("raw command mismatch")
        if key(g, len(lines), observed.pop) != result or observed:
            raise RuntimeError("wrong instruction or unused samples")
        yield name, len(cells), max(t for t, _, _ in cells), result


if __name__ == "__main__":
    for args in ((6, ((4, 3), None)), (12, ((5, 3), (6, 4), None))):
        for event in replay(*args):
            print(event, flush=True)
