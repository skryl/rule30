"""A period-34 pulse conditionally writes two operand bits at one common time."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.follow import hidden_tile_follow_phase as phase


@dataclass(frozen=True)
class Report:
    engine: str
    date: int
    inputs: str
    panel: str
    output: int


def spin(value, ticks):
    word = 2*((value >> 1) & 1) + 4*(value & 1)
    for t in range(ticks):
        word = phase.tick(word | (phase.pair(18+t) << 6)) & 63
    return f"{word:06b}"[::-1]


def lanes(select, zero, one):
    n = len(binary(select))
    if len(binary(zero)) != n or len(binary(one)) != n:
        raise ValueError("selector and alternatives must be the same width")
    # Neither lane needs the other lane's values to choose its instructions.
    a = "".join("10" if s == "0" else "01" for s in select)
    b = "".join(z+u for z, u in zip(zero, one, strict=True))
    return a, b


def compile_slots(select, zero, one):
    return phase.install(*lanes(select, zero, one))


def install(select, zero, one, operand):
    if operand not in range(4):
        raise ValueError("operand must fit two bits")
    n = len(select)
    board = compile_slots(select, zero, one)
    return Row(spin(operand+n, 156*n) + board.data, -8650*n-7)


def replay(select, zero, one, operand=0, *, edit=None, backend="auto"):
    row = install(select, zero, one, operand)
    if edit is not None and edit not in range(4):
        raise ValueError("edit must fit two bits")
    t = 8650*len(select)
    flips = []
    if edit is not None:
        flips = [(t, -5-i) for i in range(2) if (edit ^ operand) & (1 << i)]
    windows = [(t, -7, 6), (t+7, 0, 3), (t+8, 1, 1)]
    engine, (pins, panel, result) = sample(row, windows, backend, flips=flips)
    # The conjunction is evaluated only by this independent replay check.
    p = int(all((u if s == "1" else z) == "1" for s, z, u in zip(select, zero, one, strict=True)))
    h, l = divmod(operand if edit is None else edit, 2)
    expected = (f"0{operand:02b}000", f"{p ^ (h & l)}{p ^ h}{l}", str(h ^ (l & (1-p))))
    if (pins, panel, result) != expected:
        raise AssertionError((expected, (pins, panel, result)))
    return Report(engine, t, pins, panel, int(result))


def relation(a, b, *, disjoint=False):
    invert = binary(b).translate(str.maketrans("01", "10"))
    return (a, "1"*len(b), invert) if disjoint else (a, invert, b)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("left")
    parser.add_argument("right")
    parser.add_argument("--disjoint", action="store_true", help="test for no common ones")
    parser.add_argument("--operand", type=int, choices=range(4), default=0)
    parser.add_argument("--edit", type=int, choices=range(4), help="diagnostic at the register")
    args = parser.parse_args()
    trial = replay(*relation(args.left, args.right, disjoint=args.disjoint),
                   args.operand, edit=args.edit)
    print(trial.engine, "ordinary" if args.edit is None else "operand override")
    print(f"tick {trial.date} sites -7 through -2 read {trial.inputs}")
    print(f"tick {trial.date+7} sites 0 through 2 read {trial.panel}")
    print(f"tick {trial.date+8} site 1 reads {trial.output}")
