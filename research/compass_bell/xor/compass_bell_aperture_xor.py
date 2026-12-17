"""One stationary Rule 30 detector for a list of timed XOR comparisons."""

from argparse import ArgumentParser
from dataclasses import dataclass
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch.program.watch_program import STABLE, WALL
from research.watch.store.watch_store import FINAL, PACKETS, left_cone

TEXT = bytes.maketrans(b"\0\1", b"01")


class Pair(NamedTuple):
    a: int
    b: int
    pad: int


def program(pairs):
    """Use two independent control fields. No operand comparison is needed."""
    ops = []
    for a, b, pad in pairs:
        if a not in (0, 1) or b not in (0, 1) or pad < 4:
            raise ValueError("expected two bits and at least four time units")
        ops.extend([3] * (25*pad-76+(1-b)))
        ops.extend(PACKETS["0"])
        ops.extend(PACKETS[str(1-a)])
        ops.extend([3] * b)
        ops.extend(PACKETS["?"])
    return tuple(ops) + FINAL


def encode(pairs, *, west=None):
    """Build the full finite patch or just the requested part of its west side."""
    pairs = list(pairs)
    ops = program(pairs)
    width = 155*(10*sum(pad for _, _, pad in pairs)+6)
    if west is not None:
        if west <= 0:
            raise ValueError("nonpositive west width")
        width = min(width, west)
    rail = left_cone(ops, width)[::-1].translate(TEXT).decode()
    return Row(rail+f"{82 << 1:b}"[::-1], 1-width, WALL.translate(TEXT).decode(), "0")


@dataclass(frozen=True)
class Reading:
    meet: int
    b: int
    a: int
    test: int
    output: int


@dataclass(frozen=True)
class Trace:
    backend: str
    readings: tuple
    first: int | None
    through: int


def replay(pairs, backend="auto", *, full=False):
    """Sample the physical cone at every tick through the final probe."""
    pairs = list(pairs)
    through = 100*sum(pad for _, _, pad in pairs) + 60
    row = encode(pairs, west=None if full else through+6)
    windows = [(t, -5, 8) for t in range(through+1)] + [(through, 1, 13)]
    device, values = sample(row, windows, backend)
    terminal = int(values.pop()[::-1], 2)
    first = next((t for t, v in enumerate(values) if v[5:7] == "01"), None)
    start, expected = 0, None
    records = []
    for a, b, pad in pairs:
        test = start+100*(pad-1)
        meet = test-4*b
        x, y, z = values[meet-100], values[meet], values[test]
        if (int(x[0]), int(x[7])) != (1-a, 1):
            raise AssertionError(("NAND inputs", meet-100, x))
        rec = Reading(meet, int(y[4]), int(y[7]), test, int(z[7]))
        if (rec.b, rec.a, rec.output) != (b, a, a ^ b) or z[5:7] != "00":
            raise AssertionError((a, b, rec, z))
        records.append(rec)
        if rec.output:
            expected = test+1
            break
        start = test+100
        if values[start][7] != "0":
            raise AssertionError(("register did not reset", start))
    if first != expected or (first is None and terminal not in STABLE):
        raise AssertionError((first, expected, terminal))
    return Trace(device, tuple(records), first, through)


def parse(text):
    ab, pad = text.split(",")
    if len(ab) != 2 or any(x not in "01" for x in ab):
        raise ValueError("expected two bits before the comma")
    return Pair(int(ab[0]), int(ab[1]), int(pad))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("pairs", nargs="*", type=parse, help="two bits, then a comma and pad")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    print(replay(args.pairs, args.backend, full=args.full))
