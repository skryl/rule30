"""Fixed 16-cell gate comparing two two-bit Lace operands."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.lace.bobbin_lace import verify
from research.copper.loom.copper_loom import EAST, WEST, base
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary


def field(left, right, k=1):
    if k < 1:
        raise ValueError("expected a positive station")
    if len(binary(left)) != 2 or len(binary(right)) != 2:
        raise ValueError("expected two bits per operand")
    data = list(EAST*(2*k+2))
    fixed = [6+i for i in range(16) if (10571 >> i) & 1]
    for j in fixed:
        data[base(k)+j] = str(1-int(data[base(k)+j]))
    for value, sites in zip(left+right, [(11,), (18, 20), (14, 15), (17, 21)]):
        for j in sites:
            data[base(k)+j] = str(int(data[base(k)+j]) ^ int(value))
    return Row("".join(data), 0, WEST, EAST)


@dataclass(frozen=True)
class Replay:
    backend: str
    wires: tuple
    first: int | None
    diagnostic: int | None
    empty_command: int | None


def replay(left, right, k=1, backend="auto"):
    """Read two mismatch bits and the joint answer. Only the second run is edited."""
    row = field(left, right, k)
    wire = 1, base(k)+18
    windows = [(*wire, 1), (5, base(k)+13, 1), (21, base(k)+13, 1)]
    used, wires = sample(row, windows, backend)
    start = 50+572*k
    _, event = first(row, "00", start+33, backend, site=2, vertical=True)
    _, edited = first(row, "00", start+33, backend, site=2, vertical=True, flip=wire)

    # Reference calculations only. Neither one affects the prepared row.
    command = verify(left, right)
    u, v = (i != j for i, j in zip(left, right))
    if wires != [str(int(v)), str(int(u)), str(int(command is not None))]:
        raise AssertionError(wires)
    target = start + 11*int(left[1]) if command is not None else None
    gap = 11*(1+int(left[0])) if v else 0
    alternate = start+gap if not u and (v or left[1] == "0") else None
    if (event, edited) != (target, alternate):
        raise AssertionError((event, edited, target, alternate))
    return Replay(used, tuple(wires), event, edited, command)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("left")
    p.add_argument("right")
    p.add_argument("--station", type=int, default=1)
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    print(replay(args.left, args.right, args.station, args.backend))
