"""Two independent counter flags and one returning label at fixed sites."""
from argparse import ArgumentParser
from dataclasses import dataclass
from typing import Sequence

from research.double_tape.three.double_tape_three import CODE, LEAD, PERIOD, RAW
from research.double_tape.three_end.double_tape_three_end import load, mount
from research.general.orbits.orbits import cone
from research.general.rule30.rule30 import Row

LIBRARY = (2178, 570, 630, 450, 1890, 270, 420, 243, 1863, 1908, 432, 81, 624,
           2186, 621, 252, 455, 1911, 1878, 246, 405, 273, 1913, 453, 636, 626, 2184)
TURN = PERIOD * 23
WORD = "0" + LEAD + f"{CODE[1]:026b}"[::-1] + f"{RAW[2]:022b}"[::-1]


@dataclass(frozen=True)
class Line:
    """Dispatch entries in (X positive, Y positive, label) binary order."""
    inc_x: bool
    inc_y: bool
    y_first: tuple[bool, bool]
    exits: tuple[int, ...]

    def __post_init__(self):
        if len(self.exits) != 8 or any(v not in (0, 1, 2) for v in self.exits):
            raise ValueError("an exit trit for each combination of two flags and label is required")
        if len(self.y_first) != 2:
            raise ValueError("supply the order for both labels")


def _fan(values):
    a, b, c, d = values
    u, v, r, s = (b, d, a, c) if a == c else (a, c, b, d)
    last = (u, v, r if u == v else 3-u-v)
    return int(a == c), last, (last.index(r), last.index(s))


def factor(line: Line):
    """Factor only the program table, before either flag or live label is known."""
    fans = [_fan(line.exits[i:i+4]) for i in (0, 4)]
    first = [tuple(0 if q == f[0] else x+1 for q in range(3)) for x, f in enumerate(fans)]
    middle = [(y, fans[0][2][y], fans[1][2][y]) for y in range(2)]
    return first, middle, [f[1] for f in fans]


def seven(table):
    a, b, c = table
    value = LIBRARY[9*a+3*b+c]
    return tuple(value//3**i % 3 for i in range(6, -1, -1))


def command(line, x_bit, y_bit):
    f, g, h = factor(line)
    return (1, 1) + seven(f[x_bit]) + seven(g[y_bit]) + seven(h[x_bit])


def signal(add, amount, rounds):
    for i in range(rounds):
        up = add[i % len(add)]
        yield up or amount > 0
        amount = amount+1 if up else max(0, amount-1)


def keys(plan: Sequence[Line], x: int, y: int):
    if not plan or min(x, y) < 0:
        raise ValueError("expected a nonempty plan and two natural numbers")
    n = (max(x, y)+3)*len(plan)
    a = signal([r.inc_x for r in plan], x, n)
    b = signal([r.inc_y for r in plan], y, n)
    for i, (f, g) in enumerate(zip(a, b)):
        yield from command(plan[i % len(plan)], f, g)
    yield from (1, 1, 2, 2)


def install(plan, x, y, q=0, backend="auto"):
    return mount(load(tuple(keys(plan, x, y)), backend), q)


def clear(row: Row) -> Row:
    """Select label zero on a label-one row by clearing only site −2."""
    i = -2-row.start
    if not 0 <= i < len(row.data) or not row[-2] or row[7]:
        raise ValueError("expected an installed label-one row")
    return Row(row.data[:i]+"0"+row.data[i+1:], row.start, row.left, row.right)


def scan(row, rounds, extra=3*PERIOD, *, turn=TURN):
    """Read every boundary and test the entire alarm on every tick."""
    if min(rounds, extra) < 0 or turn <= 0:
        raise ValueError("invalid observation length or turn")
    ticks = turn*rounds + 5*PERIOD + extra
    target = int(WORD[::-1], 2)
    mask = (1 << len(WORD))-1
    data = int(cone(row, -407-ticks, -407+len(WORD)+ticks)[::-1], 2)
    hits = []
    states = []
    for t in range(ticks+1):
        window = (data >> (ticks-t)) & mask
        if window == target:
            hits.append(t)
        if t % turn == 0 and t <= rounds*turn:
            states.append(0 if not window >> 405 & 1 else 1+((window >> 414) & 1))
        data ^= data >> 1 | data >> 2
    return states, hits


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    args = parser.parse_args()
    plan = [Line(False, False, (False, True), (0, 2, 1, 0, 1, 0, 0, 1))]
    r = install(plan, args.x, args.y, 1)
    for seed in (r, clear(r)):
        labels, alarms = scan(seed, max(args.x, args.y)+3)
        print(f"Labels {labels}, first halt {alarms[0] if alarms else 'never'}")
