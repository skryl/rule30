"""A three-cell Rule 30 alarm for terminal writes at arbitrary record positions."""

from argparse import ArgumentParser
from collections import deque
from dataclasses import dataclass

from research.general.rule30.rule30 import Row, binary

BLANK = "000000"
LIVE = "000010"
RULES = ("0", LIVE, "0", "00000", LIVE, BLANK)


def encode(data, selectors):
    if len(data) != len(selectors):
        raise ValueError("one selector per data bit required")
    return "".join(f"{a}{b}{1-int(a)}100" for a, b in zip(binary(data), binary(selectors)))


def records(tape):
    data, selectors = binary(tape)[::6], tape[1::6]
    if encode(data, selectors) != tape:
        raise ValueError("not a six-bit record tape")
    return tuple((int(a), int(b)) for a, b in zip(data, selectors))


def board(tape, right="0"):
    """Compile independent operand positions. This does not execute the queue."""
    pairs = records(tape)
    width = 2000*len(pairs)
    center = (1 << width)-1
    for n, (a, b) in enumerate(pairs):
        for offset in (410, 428+a, 449, 467+3*b, 488):
            center ^= 257 << (500*n+offset)
    bits = []
    east = 0
    for _ in range(width):
        bits.append(str(center & 1))
        east, center = center, (center >> 1) ^ (center | east)
    return Row("".join(bits[::-1])+"01", 1-width, "10", right)


@dataclass(frozen=True)
class Source:
    writes: tuple[tuple[int, str], ...]
    generations: tuple[str, ...]
    halted: bool


def source(tape):
    """Replay four ordinary tag sweeps, recording the generated highs."""
    records(tape)
    fifo = deque(tape)
    count = 0
    writes = []
    generations = []
    for sweep in range(4):
        for _ in range(len(fifo)):
            bit = fifo.popleft()
            if bit == "1":
                issued = RULES[count % 6]
                fifo.extend(issued)
                if sweep == 1:
                    writes.append((count, issued))
            count += 1
        generations.append("".join(fifo))
    if generations[2] != generations[3] or count % 6:
        raise AssertionError("third generation failed to reproduce")
    return Source(tuple(writes), tuple(generations), not fifo)


def listen(column):
    """All starts of the five-sample single-column alarm, indexed by final tick."""
    binary(column)
    return tuple(i for i in range(16, len(column))
                 if column[i-16] == column[i] == "0" and column[i-8:i-5] == "110")


@dataclass(frozen=True)
class Orbit:
    alarms: tuple[int, ...]
    generated: tuple[int, ...]
    delivered: tuple[int, ...]
    column: str


def replay(tape, *, edits=None, right="0", extra=0):
    """Observe every raw tick. Only requested edits use record indices."""
    row = board(tape, right)
    n = len(tape)//6
    edits = {} if edits is None else dict(edits)
    if extra < 0 or any(not 0 <= j < n or v not in (0, 1) for j, v in edits.items()):
        raise ValueError("invalid horizon, edit index or replacement")
    end = n*500+extra
    x = sum(row[i] << (end+i) for i in range(-end, end+4))
    alarms, generated, column = [], [], []
    for t in range(end+1):
        origin = end-t
        if t % 500 == 451 and t//500 < n:
            value = x >> (origin+3) & 1
            generated.append(value)
            x ^= (edits.get(t//500, value) ^ value) << (origin+3)
        if ((x >> origin) & 7) == 0:
            alarms.append(t)
        column.append(str(x >> (origin+2) & 1))
        x ^= (x >> 1) | (x >> 2)
    column = "".join(column)
    if listen(column) != tuple(alarms):
        raise AssertionError("raw and temporal alarms disagree")
    delivered = tuple(int(column[500*i+452]) for i in range(n))
    return Orbit(tuple(alarms), tuple(generated), delivered, column)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("data")
    p.add_argument("selectors")
    p.add_argument("--edit", nargs=2, type=int, action="append", default=[])
    args = p.parse_args()
    tape = encode(args.data, args.selectors)
    src = source(tape)
    result = replay(tape, edits=args.edit)
    print("tape", tape)
    print("generated writes", src.writes, "halted", src.halted)
    print("generated", result.generated, "delivered", result.delivered)
    print("alarms", result.alarms)


if __name__ == "__main__":
    main()
