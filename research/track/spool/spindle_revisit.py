"""Read, change and reread X on the same eight right-moving Rule 30 rays."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


class Visit(NamedTuple):
    block: str
    control: int
    second_letter: str
    answer: int
    next_block: str


def bits(value, width):
    return f"{value:0{width}b}"[::-1]


def letter(a):
    return 128 >> a


def initial(a, c):
    if a not in (0, 1) or c not in (0, 1):
        raise ValueError("expected a value bit and a control bit")
    q = 256*(0x54FA+0x2000*c)+letter(a)
    return Row(bits(q, 23), right=bits(0x304D, 14))


def counter(v, c):
    if v not in range(8) or c not in (0, 1):
        raise ValueError("expected a three-bit value and a control bit")
    q = 1024*(0x4EC+512*c)+4*letter(v & 1)+2*((v ^ (v >> 1)) & 1)+(v >> 2)
    return Row(bits(q, 22), right=bits(0x14B2AD3, 26))


def decode(block):
    high, middle = map(int, block[:2])
    word = block[2:10][::-1]
    if word not in ("10000000", "01000000"):
        raise ValueError("invalid literal X byte")
    low = int(word[1])
    return 4*high+2*(middle ^ low)+low


def _flip(cycles, edit, ticks, options):
    if cycles < 1:
        raise ValueError("expected a positive cycle count")
    if edit is None:
        return None
    turn, name = edit
    if not 0 <= turn < cycles or name not in options:
        raise ValueError("bad turn or edit name")
    age, offset = options[name]
    date = ticks*turn+age
    return date, date+offset


def replay(a, c, cycles, backend="auto", *, edit=None):
    """Sample the optional control and answer interventions *before* the flip."""
    flip = _flip(cycles, edit, 1536, {"control": (1, 21), "answer": (1534, 7)})
    windows = ((t+age, t+age+i, w) for t in range(0, cycles*1536, 1536)
               for age, i, w in ((0, 0, 23), (1, 21, 1), (1132, 8, 8),
                                 (1534, 7, 1), (1536, 0, 23)))
    engine, raw = sample(initial(a, c), windows, backend, flip=flip)
    return engine, [Visit(x, int(q), y[::-1], int(b), z)
                    for x, q, y, b, z in zip(*[iter(raw)]*5)]


def count(v, c, cycles, backend="auto", *, edit=None):
    flip = _flip(cycles, edit, 544, {"control": (0, 19), "high": (0, 0)})
    windows = ((t, t, 22) for t in range(0, 544*cycles+1, 544))
    return sample(counter(v, c), windows, backend, flip=flip)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("value", type=int)
    parser.add_argument("control", type=int, choices=(0, 1))
    parser.add_argument("--counter", action="store_true")
    parser.add_argument("--cycles", type=int, default=6)
    parser.add_argument("--edit", nargs=2, metavar=("TURN", "PIN"),
                        help="turn number and control, answer or high")
    args = parser.parse_args()
    run = count if args.counter else replay
    change = None if args.edit is None else (int(args.edit[0]), args.edit[1])
    name, records = run(args.value, args.control, args.cycles, edit=change)
    print(name)
    for k, record in enumerate(records):
        if args.counter:
            print(k, "X", record[2:10][::-1], "value", decode(record), "enable", record[19])
        else:
            print(k, "X", record.block[:8][::-1], "age 1", record.control,
                  "age 1132", record.second_letter, "age 1534", record.answer,
                  "X'", record.next_block[:8][::-1])
