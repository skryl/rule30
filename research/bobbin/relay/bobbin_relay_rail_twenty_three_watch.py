"""The period-23 memory array and nine-cell moving clock detector.

All observations of installed arrays use ordinary forward Rule 30 ticks.
Build orbit_fast for the AVX-accelerated runner where supported.
"""
from argparse import ArgumentParser
from itertools import product

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary

BASE = 0x69BD30EA4F553AABD63A614C3E56D2AB9554C7987AD026A8B559AAB0F21E98BF855E2AA1563
TILE = (
    0xD37A61D49EAA7557AC74C2987CADA5572AA9FB419C1689DC01DB80BDF3B06459357D767BF31563181FC4C215A8326,
    0xD37A61D49EAA7557AC74C2987CADA5572B1FEB0A19FAC6E4F09F551471694C445FFECD79B6906FA8E16D190E3F9D6,
)
CLOCK = "00212121212121212121202"[::-1]
EAST = f"{BASE:0299b}"
WEST = f"{TILE[0]:0372b}"[::-1]


def board(data: str) -> Row:
    """Bit zero is the first character and the easternmost memory tile."""
    patch = "".join(f"{TILE[int(b)]:0372b}" for b in reversed(binary(data)))
    return Row(patch, -len(patch), WEST, EAST)


def clip(k: int, data: str) -> Row:
    """Retain 46k+3 cells of the eastern clock and set the remaining east blank."""
    if k < 0:
        raise ValueError("negative cycle count")
    x = board(data)
    n = 46*k+3
    return Row(x.data + (EAST*(n//299+1))[:n], x.start, WEST)


def cycle(word: int, width: int):
    """One nominal cycle with prescribed incoming trits, including both endpoints."""
    yield word
    for q in CLOCK:
        word ^= word << 1 | word << 2 | ((1 << int(q))-1)
        word &= (1 << width)-1
        yield word


def phases():
    """All nominal states of one tile, starting with bit zero."""
    for word in TILE:
        yield from list(cycle(word, 372))[:-1]


def locations():
    """Find all shortest windows whose unaffected cells identify all 46 states."""
    words = tuple(phases())
    # A first change may reach either of the two easternmost cells.
    # Six further cells are necessary to distinguish 46 states.
    for width in range(8, 373):
        mask = (1 << (width-2))-1
        offsets = [s for s in range(373-width) if
                   len({word >> (s+2) & mask for word in words}) == 46]
        if offsets:
            return width, offsets
    raise ValueError("no distinguishing window")


CODES = tuple(word >> 170 & 511 for word in phases())
TABLE = sum(index << (6*(value >> 2)) for index, value in enumerate(CODES))


def decode(view: int) -> tuple[int, int]:
    """Nominal bit and phase from seven cells. Valid through the first alarm."""
    if not 0 <= view < 512:
        raise ValueError("expected a nine-bit view")
    index = TABLE >> (6*(view >> 2)) & 63
    return divmod(index, 23)


def alarm(view: int) -> bool:
    """One local test with no time, phase, data or history argument."""
    bit, phase = decode(view)
    return view != CODES[23*bit+phase]


def windows(row: Row, i: int, through: int, *, backend="auto") -> tuple[str, list[int]]:
    """All nine-cell windows on tile i, including tick zero and the final tick."""
    if i < 0 or through < 0:
        raise ValueError("negative index or time")
    scan = ((t, t-372*i-179, 9) for t in range(through+1))
    engine, raw = sample(row, scan, backend)
    return engine, [int(word, 2) for word in raw]


def first(row: Row, i: int, through: int, *, backend="auto") -> tuple[str, int | None]:
    """Find the first local alarm in a finite forward run, if present."""
    engine, views = windows(row, i, through, backend=backend)
    return engine, next((t for t, view in enumerate(views) if alarm(view)), None)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("data", nargs="?", default="010")
    p.add_argument("--cycles", type=int, default=5)
    p.add_argument("--through", type=int, default=1200)
    p.add_argument("--search", action="store_true")
    args = p.parse_args()
    if args.search:
        print("shortest phase-identifying windows", locations())
    rows = {"array": board(args.data), "clip": clip(args.cycles, args.data)}
    for name, i in product(rows, range(len(args.data))):
        engine, views = windows(rows[name], i, args.through)
        t = next((t for t, view in enumerate(views) if alarm(view)), None)
        if t is None:
            result = f"quiet through {args.through}"
        else:
            bit, phase = decode(views[t])
            result = f"first at {t}, word {views[t]:09b}, nominal bit {bit}, phase {phase}"
        print(f"{name} tile {i}, {result}, {engine}")


if __name__ == "__main__":
    main()
