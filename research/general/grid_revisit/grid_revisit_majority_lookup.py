"""A running pulse counter selects two independent table pins.

The quotient of the generated count by two selects the first marked
record. Its raw cell controls OR and the following increment.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit import grid_revisit_majority_signed as s
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary


RECORD = "WVAS"


def install(program: str, bits: str, data: str, other: str) -> Row:
    """Each address and table variable occupies just one initial cell."""
    if len(program) != len(binary(bits)):
        raise ValueError("one operand per address instruction required")
    if not data or len(binary(data)) != len(binary(other)):
        raise ValueError("two nonempty table lanes of equal length required")
    board = s.layout(program+RECORD*len(data))
    table = "".join(d+e+"11" for d, e in zip(data, other, strict=True))
    return board.load(bits+table)


def point(length: int, m: int, j: int) -> tuple[int, int]:
    if length < 0 or not 0 <= j < m:
        raise ValueError("invalid address program length or table index")
    return s.contact(length+4*m, length+4*j+1, j)


@dataclass(frozen=True)
class Access:
    index: int
    tick: int
    site: int
    raw: int
    combined: int
    carry: int


def observe(row: Row, length: int, m: int, *, backend="auto", flip_at=None):
    """Find the first marked record. A diagnostic flip uses its original index.

    The flip is after reading the first bit. The later marker at that same
    cut can change, so only the unedited orbit is used to locate the access.
    """
    if m < 1:
        raise ValueError("empty table")
    flip = None if flip_at is None else point(length, m, flip_at)
    cells = []
    for j in range(m):
        t, p = point(length, m, j)
        for stage in range(3):
            for dt in (0, 4):
                cells.append((t+168*stage+dt, p-78*stage+dt, 1))
    engine, raw = sample(row, cells, backend, flip=flip)
    for j in range(m):
        d, mark, combined, ready, active, low = map(int, raw[6*j:6*j+6])
        selected = mark if flip_at is None else j == flip_at
        if selected:
            if not ready or not active:
                raise RuntimeError("the selected command failed to reach the increment")
            return engine, Access(j, *point(length, m, j), d, combined, 1-low)
        if (d, mark, combined, ready, active, low) != (1, 0, 1, 0, 1, 0):
            raise RuntimeError("unexpected early response")
    raise RuntimeError("no marked query within the installed table")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("program", nargs="?", default="AOOO")
    parser.add_argument("bits", nargs="?", default="1000")
    parser.add_argument("data", nargs="?", default="01011")
    parser.add_argument("other", nargs="?", default="11100")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--flip", action="store_true")
    opt = parser.parse_args()
    row = install(opt.program, opt.bits, opt.data, opt.other)
    n, m = len(opt.program), len(opt.data)
    engine, a = observe(row, n, m, backend=opt.backend)
    print("runner", engine, "sites", len(row.data))
    print("ordinary", a)
    want = list(s.expected(opt.program, opt.bits))[-1]//2
    d = int(opt.data[want])
    e = int(opt.other[want])
    if (a.index, a.raw, a.combined, a.carry) != (want, d, d | e, d | e):
        raise RuntimeError("lookup mismatch")
    if opt.flip:
        _, trial = observe(row, n, m, backend=opt.backend, flip_at=a.index)
        print("diagnostic", trial)
        if trial.combined != ((1-d) | e) or trial.carry != trial.combined:
            raise RuntimeError("causal trial mismatch")


if __name__ == "__main__":
    main()
