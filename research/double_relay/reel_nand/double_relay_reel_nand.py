"""Autonomous NAND and copy. Every input change in a replay is optional."""
import argparse
from dataclasses import dataclass
from functools import lru_cache

from research.general.packets.relay import evolve
from research.general.rule30.rule30 import Row, binary

MERGE = 95
RESTORE = 771637
STARTER = 34
WEST = 6408515041


def pair(word):
    if len(binary(word)) != 2:
        raise ValueError("expected two binary digits")
    return tuple(map(int, word))


def code(word):
    a, b = pair(word)
    return 51 + 8*a + 128*b


def read(packet):
    return f"{(packet >> 3) & 1}{(packet >> 7) & 1}"


def update(word):
    a, b = pair(word)
    return f"{1 ^ (a & b)}{a}"


def _load(command, width, ticks, target):
    """Target and answer are in increasing site order."""
    x = command
    out = [f"{x:0{width}b}"]
    mask = (1 << (2*ticks))-1
    for a in reversed(target):
        bit = (evolve(x << 1, ticks) ^ int(a)) & 1
        out.append(str(bit))
        x = ((x << 1) | bit) & mask
    return "".join(out)[::-1]


def prepare(target):
    """Invert one round. The first command includes three fixed data sites."""
    second = _load(RESTORE, 26, 15, target)
    first = _load(12383, 15, 11, second)
    if first[-3:] != "110":
        raise AssertionError("wrong packet header")
    return first[:-3]


@lru_cache(maxsize=32)
def west(turns):
    """The exact prefix of the shared infinite west needed for this run.

    One 52-site context is enough for each new outward bit. Each new
    bit sends the cell 38 positions to its east back to that same offset
    in the moving row.
    """
    if turns < 1:
        raise ValueError("expected positive turns")
    first = prepare("")
    if int(first[::-1], 2) != WEST:
        raise AssertionError("initial compiler mismatch")
    x = WEST | (51 << 38)
    out = [first[::-1]]
    for _ in range(38*(turns-1)):
        bit = (evolve(x << 1, 26) ^ (x >> 37)) & 1
        x = ((x << 1) | bit) & ((1 << 52)-1)
        out.append(str(bit))
    return "".join(out)[::-1]


def start(word, turns, *, launch=False, right="0"):
    """A finite cone of the ordinary seed, padded by zeros beyond the west."""
    a, b = pair(word)
    left = west(turns)
    if launch:
        left = _load(STARTER, 10, 6, left)
        data = f"{3 + 8*a + 64*b:010b}"[::-1]
    else:
        data = f"{code(word):08b}"[::-1]
    return Row(left+data, -len(left), "0", right)


@dataclass(frozen=True)
class Visit:
    tick: int
    origin: int
    actual: str
    operand: str
    middle: int
    conjunction: int
    touched: bool
    result: str


def replay(word, turns, *, launch=False, right="0", edits=None, touch=()):
    """Run the actual cone. Check intermediate and final packets without reloading.

    edits is an optional map from zero-based visits to masks 10, 01 or
    11. touch is an optional set of visits with a single intervention
    on the already generated conjunction at +12.
    """
    edits = {} if edits is None else edits
    touch = set(touch)
    if any(not 0 <= k < turns for k in set(edits) | touch):
        raise ValueError("edit outside run")
    row = start(word, turns, launch=launch, right=right)
    # The final eight-cell cone has 14 extra eastern cells per turn.
    hi = (9 if launch else 7)+14*turns
    x = int("".join(str(row[j]) for j in range(hi, row.start-1, -1)), 2)
    i, tick, origin = -row.start, 0, 0
    if launch:
        x = evolve(x, 6)
        i, tick, origin = i-10, 6, -4
        a, b = pair(word)
        if (x >> i) & 255 != code(f"{1-a}{1-b}"):
            raise AssertionError("failed to launch both operands")
    visits = []
    for k in range(turns):
        if (x >> (i-38)) & ((1 << 38)-1) != WEST:
            raise AssertionError(f"lost command at visit {k}")
        actual = read(x >> i)
        if (x >> i) & 255 != code(actual):
            raise AssertionError(f"noncanonical packet at visit {k}")
        if k in edits:
            a, b = pair(edits[k])
            x ^= (8*a + 128*b) << i
        operand = read(x >> i)
        a, b = pair(operand)
        x = evolve(x, 11)
        middle = (x >> (i-12)) & 15
        if middle != (3+8*(1-b) if a else 6):
            raise AssertionError(f"wrong selected code at visit {k}")
        if (x >> (i-38)) & ((1 << 26)-1) != RESTORE:
            raise AssertionError(f"lost return command at visit {k}")
        x = evolve(x, 1)
        conjunction = (x >> (i-11)) & 1
        if conjunction != (a & b):
            raise AssertionError(f"wrong conjunction at visit {k}")
        expected = code(update(operand))
        if k in touch:
            x ^= 1 << (i-11)
            expected ^= 8*a
        x = evolve(x, 14)
        result = (x >> (i-38)) & 255
        if result != expected:
            raise AssertionError(f"wrong regenerated pair at visit {k}")
        visits.append(Visit(tick, origin, actual, operand, middle,
                            conjunction, k in touch, read(result)))
        i, tick, origin = i-38, tick+26, origin-12
    return visits


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("-n", type=int, default=8)
    parser.add_argument("--launch", action="store_true")
    parser.add_argument("--edit", nargs=2, action="append", default=[],
                        metavar=("TURN", "MASK"), help="toggle A, B or both")
    parser.add_argument("--touch", type=int, action="append", default=[],
                        help="toggle the generated conjunction at +12")
    args = parser.parse_args()
    edits = {int(k): m for k, m in args.edit}
    for v in replay(args.word, args.n, launch=args.launch, edits=edits, touch=args.touch):
        touched = "*" if v.touched else " "
        print(f"t={v.tick:4} J={v.origin:4}  {v.actual}  input {v.operand}"
              f"  M={v.middle:2}  AND={v.conjunction}{touched}  next {v.result}")


if __name__ == "__main__":
    main()
