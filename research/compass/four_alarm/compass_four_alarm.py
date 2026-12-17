"""Stationary test of the initial unbounded register on a protected left tail."""
import argparse

from research.compass.four_counter import compass_four_counter as counter
from research.compass.four.compass_four import TICKS, WIDTH
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


BASE = Row(counter.BASE.data, left="0110010")
CODES = (36, 62, 2, 70, 106, 43, 40, 45)


def alarm(cells):
    """Input is the seven-bit word in order of increasing physical site."""
    if len(cells) != 7 or not set(cells) <= {"0", "1"}:
        raise ValueError("expected sites 0 through 6")
    return int(cells[::-1], 2) not in CODES


def install(x, y, backend="auto"):
    """Translate a finite patch of the ordinary base orbit left by tick sites."""
    tick = TICKS * counter.rank(x, y)
    _, (cells,) = sample(BASE, [(tick, 0, tick + WIDTH)], backend)
    return Row(cells, -tick, left=BASE.left)


def lag(y):
    """Predicted first hit for X=1, calculated independently of the detector."""
    if y < 0:
        raise ValueError("expected Y >= 0")
    if not y:
        return None
    if y % 4:
        return 0
    groups = y // 4
    i = (groups & -groups).bit_length() - 1
    return -counter.calibrate(i+1, BASE).taps[i]


def replay(y, rounds=16, width=3, backend="auto"):
    """Run one orbit. The stationary test observes every tick requested."""
    if rounds < 0:
        raise ValueError("expected nonnegative round count")
    row = install(1, y, backend)
    reader = counter.calibrate(width, BASE)
    depth = -min(reader.taps, default=0)
    windows = []
    for tick in range(rounds*TICKS + 1):
        windows.append((tick, 0, 7))
        if tick % TICKS == 0:
            windows.append((tick, tick-depth, depth+WIDTH))
    _, result = sample(row, windows, backend)
    cells = iter(result)
    hit = None
    records = []
    x = 1
    for tick in range(rounds*TICKS + 1):
        fixed = next(cells)
        if alarm(fixed) and hit is None:
            hit = tick, fixed
        if tick % TICKS == 0:
            raw = next(cells)
            value = reader.read(lambda j: int(raw[depth+j]))
            if value != (x, y % (4 << width)) or raw[depth+6:] != BASE.data[6:]:
                raise AssertionError((tick, value, x, y, raw))
            records.append((tick, x, y, value[1], fixed))
            x, y = counter.advance(x, y)
    return hit, records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("y", nargs="?", type=int, default=8)
    parser.add_argument("--rounds", type=int, default=16)
    parser.add_argument("--width", type=int, default=3)
    parser.add_argument("--backend", default="auto",
                        choices=["auto", "avx512", "avx2", "scalar", "python"])
    args = parser.parse_args()
    first, rows = replay(args.y, args.rounds, args.width, args.backend)
    if first is None:
        print(f"No alarm through tick {args.rounds*TICKS}.")
    else:
        print(f"First alarm at tick {first[0]} on word {first[1]}.")
    print("    tick  X       Y  decoded Y  fixed sites 0..6")
    for tick, x, y, residue, fixed in rows:
        print(f"{tick:8d}  {x}  {y:6d}  {residue:9d}  {fixed}")
