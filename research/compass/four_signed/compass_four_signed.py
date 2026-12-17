"""A four-state X, a signed Y and a fixed nine-site Rule 30 marker."""
import argparse
from subprocess import run

from research.general.branches.branch import INVERSE_EXE, restore
from research.compass.four.compass_four import COUNTER, TICKS, WIDTH, state
from research.compass.four_counter.compass_four_counter import PLACE, advance
from research.general.orbits.orbits import cone, sample
from research.quick.jump.quick_jump import PERIOD
from research.general.rule30.rule30 import Row


MARKER = "111001010"
BASE = Row(state(COUNTER, 11), left="".join(map(str, PERIOD)))


def rank(x, y):
    """Signed number of controller rounds from (3, 0)."""
    if not 0 <= x < 4:
        raise ValueError("expected 0 <= X < 4")
    return 8*(y//2) + PLACE[x][y % 2] - 4


def raw(x, y):
    """The second bit of Y is stored complemented."""
    return 8*(x % 2) + 4*(y % 2) + 2*(x//2) + 1 - (y//2 % 2)


def inverse(ticks, target, backend="auto"):
    """Invert the complete moving window, with both right inputs blank."""
    if backend == "python" or (backend == "auto" and not INVERSE_EXE.is_file()):
        return restore(ticks, target, (0,))
    output = run([INVERSE_EXE, backend], input=f"{ticks}\n0\n{target}\n",
                 text=True, capture_output=True, check=True)
    name, cells = output.stdout.splitlines()
    if len(cells) != len(target) or backend not in ("auto", name):
        raise AssertionError("invalid inverse scan")
    return cells


def world(z, backend="auto"):
    """Full physical patch at signed round z. Left period indexed outwards."""
    tick = TICKS*z
    if z >= 0:
        start = -124*z
        _, (data,) = sample(BASE, [(tick, start, WIDTH + tick - start)], backend)
    else:
        start = 31*tick//2
        target = cone(BASE, start-tick, WIDTH)
        data = inverse(-tick, target, backend)
    return Row(data, start, left=BASE.left)


def install(x, y, backend="auto"):
    return world(rank(x, y), backend)


def replay(x, y, rounds=8, backend="auto"):
    """Every marker observation and every register sample on a single run."""
    if rounds < 0:
        raise ValueError("round count must be nonnegative")
    row = install(x, y, backend)
    offset = TICKS*rank(x, y)
    windows = []
    for tick in range(rounds*TICKS + 1):
        windows.append((tick, 0, len(MARKER)))
        if tick % TICKS == 0:
            windows.append((tick, offset+tick, WIDTH))
    _, data = sample(row, windows, backend)
    cells = iter(data)
    hits = []
    records = []
    for tick in range(rounds*TICKS + 1):
        fixed = next(cells)
        if fixed == MARKER:
            hits.append(tick)
        if tick % TICKS == 0:
            code = next(cells)
            if code != state(COUNTER, raw(x, y)) or TICKS*rank(x, y) != offset+tick:
                raise AssertionError((tick, code, x, y))
            records.append((tick, offset+tick, x, y, fixed))
            x, y = advance(x, y)
    return hits, records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", nargs="?", type=int, default=1)
    parser.add_argument("y", nargs="?", type=int, default=0)
    parser.add_argument("--rounds", type=int, default=8)
    parser.add_argument("--backend", default="auto",
                        choices=["auto", "avx512", "avx2", "scalar", "python"])
    args = parser.parse_args()
    hits, records = replay(args.x, args.y, args.rounds, args.backend)
    print("    tick    origin  X        Y  sites 0..8")
    for tick, origin, x, y, fixed in records:
        print(f"{tick:8d}  {origin:8d}  {x}  {y:7d}  {fixed}")
    print(f"All marker hits through tick {TICKS*args.rounds}", hits)
