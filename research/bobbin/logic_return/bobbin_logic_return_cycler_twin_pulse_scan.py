"""Literal five-appendant replay of the delayed list and its released registers."""

from __future__ import annotations

import argparse
from collections import deque
from dataclasses import dataclass

RULES = ("10000", "00100", "01000", "0", "00110")
DELAY = str.maketrans({"1": "333133", "3": "1"})


def queue(counts: list[int]) -> str:
    """Return high labels, with the first vote at the right edge."""
    word = ""
    for count in reversed(counts):
        if count < 0:
            raise ValueError("expected nonnegative counts")
        word = word.translate(DELAY).translate(DELAY) + "11111" + "3" * count
    return word


def undelay(word: str) -> str:
    result = []
    i = 0
    while i < len(word):
        if word[i] == "1":
            result.append("3")
            i += 1
        elif word.startswith("333133", i):
            result.append("1")
            i += 6
        else:
            raise ValueError("invalid delay")
    return "".join(result)


def decode_queue(word: str) -> list[int]:
    result = []
    while word:
        base = word.rstrip("3")
        if not base.endswith("11111"):
            raise ValueError("missing delimiter")
        result.append(len(word) - len(base))
        word = undelay(undelay(base[:-5]))
    return result


def decode(phase: int, word: str) -> tuple[int, int | None, list[int]]:
    """Read an update boundary without knowing the time, operand, or list."""
    if phase == 0:
        rest = word.lstrip("1")
        width = len(word) - len(rest)
        if not width or set(rest) - {"0", "2"}:
            raise ValueError("invalid holding bank")
        return width - 1, None, decode_queue(rest.translate(str.maketrans("02", "13")))
    if phase != 4 or "0" not in word:
        raise ValueError("expected a released bank")
    age = word.index("0")
    pieces = word.split("0")
    width = len(pieces) - 1
    if any(part != "1" * age for part in pieces[:-1]):
        raise ValueError("invalid growing bank")
    rest = pieces[-1]
    symbols = []
    i = len(rest)
    while i:
        if rest[i - 1] == "1":
            symbols.append("3")
            i -= 1
        elif rest[i - 1] == "4" and i > age and rest[i - age - 1:i - 1] == "1" * age:
            symbols.append("1")
            i -= age + 1
        else:
            raise ValueError("invalid marker")
    return width - 1, age, decode_queue("".join(reversed(symbols)))


def literal(y: int, counts: list[int]) -> str:
    if y < 0:
        raise ValueError("expected a nonnegative payload")
    labels = "2" * (y + 1) + queue(counts)
    return "".join("0" * int(d) + "1" + "0" * (4 - int(d)) for d in labels) + "0"


@dataclass(frozen=True)
class Snapshot:
    sweep: int
    commands: int
    rear: int
    labels: str
    first_double: int | None


def replay(bits: str, sweeps: int):
    """Run one ordinary queue. Observations never supply commands or phases."""
    fifo = deque(bits)
    tick = 0
    first_double = None
    for sweep in range(sweeps + 1):
        labels = "".join(str((tick + i) % 5) for i, b in enumerate(fifo) if b == "1")
        yield Snapshot(sweep, tick, (tick + len(fifo)) % 5, labels, first_double)
        if sweep == sweeps:
            return
        for _ in range(len(fifo)):
            if first_double is None and len(fifo) >= 2 and fifo[0] == fifo[1] == "1":
                first_double = tick
            if fifo.popleft() == "1":
                fifo.extend(RULES[tick % 5])
            tick += 1


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("counts", nargs="+", type=int)
    parser.add_argument("--y", type=int, default=2)
    parser.add_argument("--updates", type=int, default=3)
    args = parser.parse_args()
    i = next((i for i, n in enumerate(args.counts) if n % 5), None)
    if i is None or args.counts[i] % 5 not in (3, 4):
        parser.error("the first nonzero residue must be 3 or 4")
    grow = args.counts[i] % 5 == 3
    start, period = 2 * i + 2, 3 if grow else 2
    bits = literal(args.y, args.counts)
    print("initial bits", len(bits))
    for row in replay(bits, start + args.updates * period):
        if row.sweep >= start and (row.sweep - start) % period == 0:
            values = decode(row.rear, row.labels)
            print(row.sweep, row.commands, row.rear, len(row.labels), values, row.first_double)


if __name__ == "__main__":
    main()
