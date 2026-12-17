"""Run the moving four-slot queue whose departing head controls a write."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly_four.hidden_tile_holly_four import words
from research.hidden_tile.holly_home.hidden_tile_holly_home import load
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

CODE = (4, 0, 6, 11, 2, 1, 5, 7, 12, 8, 14, 3, 10, 9, 13, 15)
STEP = 431285
COMMON = ((327498,) + (STEP,)*15 + (311962,) + (STEP,)*11
          + (327498,) + (STEP,)*18 + (98689,) + (STEP,)*35)


def commands(op):
    return (STEP,)*(25 if op == "N" else 17) + COMMON


def advance(bits, op):
    a, b, c, d = map(int, bits)
    if (b, c, d) == (1, 0, 0):
        new = a ^ (op == "N")
    else:
        new = int(b+c+d >= 2)
    return bits[1:]+str(new)


@lru_cache(maxsize=12)
def west(program, backend):
    keys = tuple(key for op in program for key in commands(op)) + (STEP,)*3
    return load(keys, "", backend)


@dataclass(frozen=True)
class Result:
    backend: str
    records: tuple


def replay(bits, program, *, flip=None, backend="auto", right="0"):
    """The optional single-cell flip is applied at the start of the specified turn."""
    if len(bits) != 4 or set(bits) - set("01"):
        raise ValueError("expected four bits, oldest first")
    if not program or set(program) - set("NC"):
        raise ValueError("choose a nonempty sequence of N and C")
    if flip is not None and flip not in range(len(program)):
        raise ValueError("flip must select an instruction")
    y = west(program, backend)
    shells, _ = words()
    row = Row(y+shells[CODE[int(bits, 2)]], -len(y), right=right)
    points, stations = [], []
    x = t = 0
    for op in program+" ":
        stations.append((t, x))
        points.extend([(t, x, 30), (t+11, x+6, 1), (t+31, x+10, 1), (t+37, x-3, 1)])
        t += 13*len(commands(op))
        x -= 6*len(commands(op))
    edit = None if flip is None else (stations[flip][0], stations[flip][1]+21)
    actual, data = sample(row, points, backend, flip=edit)
    records = []
    for k, (t, x) in enumerate(stations):
        raw, third, head, second = data[4*k:4*k+4]
        if not raw.startswith(shells[CODE[int(bits, 2)]]):
            raise AssertionError(("bad packet", k, bits, raw))
        if k != flip:
            observed = head+str(1-int(second))+third+str(1-int(raw[16]))
            if observed != bits:
                raise AssertionError(("bad slots", k, bits, observed))
        if bits[1:] == "100" and raw[21] != bits[0]:
            raise AssertionError(("head contact", k, bits, raw[21]))
        records.append((t, x, bits))
        if k < len(program):
            if k == flip and bits == "0100":
                bits = "1100"
            bits = advance(bits, program[k])
    return Result(actual, tuple(records))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="four bits, oldest first")
    parser.add_argument("program", help="N negates and C copies the head in context 100")
    parser.add_argument("--flip", type=int, help="flip offset 21 just before this turn")
    args = parser.parse_args()
    try:
        result = replay(**vars(args))
    except ValueError as e:
        parser.error(str(e))
    print(result.backend, "oldest first")
    print("   tick  origin  slots  op")
    for k, (tick, x, bits) in enumerate(result.records):
        op = args.program[k] if k < len(args.program) else ""
        note = "  edit after sampling" if k == args.flip else ""
        print(f"{tick:7d}  {x:6d}   {bits}   {op}{note}")


if __name__ == "__main__":
    main()
