"""Raw Rule 30 replay of a timed growing carry register.

Physical sites increase eastward. Relative ray z at local time t lies
at site delay+t−cut−31+z. No count or control decisions are supplied
to the installer. Tests on the returning cells are optional interventions.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay import bobbin_relay_rail_twin_guard as guard
from research.bobbin.relay.bobbin_relay_rail_twin_race import MINUS, PLUS, PULSE, _Compiler
from research.general.grid_revisit.grid_revisit_clock_rail_restart import FORK, KEEP, STEPS
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

SEED = 0xABEBA99F


def script(k: int) -> str:
    """One input charge, a live nonzero test and 32*k−1 further charges."""
    if k < 1:
        raise ValueError("expected a positive launch length")
    return "1?" + "1"*(32*k-1)


def paired(k: int, select: int, low: int, high: int) -> "Board":
    """At visit 15*k write NAND (select=0) or OR (select=1) of low, high.

    k controls the delay before the demonstrated choice. All operand pairs
    share one program. Only the initial register phase encodes low and high.
    """
    if k < 1 or low not in (0, 1) or high not in (0, 1):
        raise ValueError("expected positive k and two register bits")
    phase = ((0, 4), (2, 6))[low][high]
    return install(script(1) + "+"*(32*k), select, (phase-k-1) % 8)


def _initial(r: int, width: int) -> int:
    """West prefix of the independently loaded HeadPilot reference phase."""
    ticks = 480*r+458
    word = (((1 << (2*ticks+2))-1)//3) << width
    for _ in range(ticks):
        word ^= (word >> 1) | (word >> 2)
    return int(f"{word % (1 << width):0{width}b}"[::-1], 2)


def controller(program: str) -> _Compiler:
    """Partially compile the Restart script before choosing a receiver."""
    if set(program)-STEPS.keys():
        raise ValueError("expected a Restart program")
    c = _Compiler()
    c.append(KEEP, 19, PULSE[:4])
    for op in program:
        if op in guard.CODES:
            for j, bit in enumerate(guard.CODES[op]):
                c.append(guard.GUARDS[int(bit)], 195, PULSE*9)
                c.append(MINUS, 713, PULSE*(33+j))
        else:
            if op in "?!":
                c.append(FORK, 11, "")
            c.append(PLUS if op in "!0" else MINUS, 713, PULSE*33)
    return c


@lru_cache(maxsize=8)
def _install(program: str, r: int):
    if r < 0:
        raise ValueError("expected a nonnegative preload")
    c = controller(program)
    cut = c.width+3
    budget = 15*len(program)+24
    c.append(SEED, 32, "")
    c.append(_initial(r, 4*budget), 4*budget, "")
    return cut, budget, c.depth, f"{c.word:0{c.width}b}"


@dataclass(frozen=True)
class Board:
    row: Row
    cut: int
    budget: int
    delay: int

    def cell(self, t: int, z: int) -> tuple[int, int]:
        """Absolute tick and site of a relative cell."""
        return self.delay+t, self.delay+t-self.cut-31+z


def install(program: str, a: int, r: int = 0) -> Board:
    """Assemble one finite patch on a blank line. The pin is at −2."""
    if a not in (0, 1):
        raise ValueError("expected a binary input")
    cut, budget, delay, tape = _install(program, r)
    data = tape+f"{int(a)}00"
    return Board(Row(data, 1-len(data), "0", "0"), cut, budget, delay)


@dataclass(frozen=True)
class Visit:
    index: int
    time: int
    origin: int
    low: int
    high: int
    target: int
    release: int
    middle: str
    written: int


@dataclass(frozen=True)
class Report:
    engine: str
    departure: int | None
    trit: int | None
    visits: tuple[Visit, ...]


def replay(board: Board, *, flip=None, backend="auto") -> Report:
    """Record every trit and all −17..−15 data until the first departure.

    flip=("low", s) changes ray −15 just after the sample at visit s.
    flip=("release", s) changes the emitted ray −1 one tick later.
    Diagnostic changes take place after reading the specified cell.
    """
    change = None
    if flip is not None:
        case, s = flip
        if case not in ("low", "release") or s < 0 or 32*s+23 > board.budget:
            raise ValueError("expected (low or release, in-range strobe)")
        change = (board.cell(32*s+23, -15) if case == "low"
                  else board.cell(32*s+24, -1))
    windows = [(*board.cell(t, -17), 19) for t in range(board.budget+10)]
    engine, raw = sample(board.row, windows, backend, flip=change)
    departure = trit = None
    for t, word in enumerate(raw[:board.budget+1]):
        digit = 2 if word[17] == "1" else int(word[18])
        if digit != 2-(t % 2):
            departure, trit = t, digit
            break
    visits = []
    stop = departure if departure is not None else board.budget
    for t in range(23, stop+1, 32):
        target, high, low = map(int, raw[t][:3])
        visits.append(Visit((t-23)//32, *board.cell(t, 0), low, high, target,
                            int(raw[t+1][16]), raw[t+8][:3], int(raw[t+9][0])))
    return Report(engine, departure, trit, tuple(visits))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--groups", type=int, default=1)
    parser.add_argument("--program", help="Restart program over +-.?!10")
    parser.add_argument("--pair", choices=("00", "01", "10", "11"),
                        help="set the two generated operands at visit 15*groups")
    parser.add_argument("--pin", type=int, default=1, choices=(0, 1))
    parser.add_argument("--preload", type=int, default=0)
    parser.add_argument("--edit", choices=("low", "release"))
    parser.add_argument("--visit", type=int, default=15)
    args = parser.parse_args()
    v = script(args.groups) if args.program is None else args.program
    b = (paired(args.groups, args.pin, *map(int, args.pair))
         if args.pair else install(v, args.pin, args.preload))
    edit = (args.edit, args.visit) if args.edit else None
    result = replay(b, flip=edit)
    print(f"{result.engine}  width={len(b.row.data)}  delay={b.delay}  cut={b.cut}")
    print(f"First drive deviation at +{result.departure}, trit {result.trit}")
    print("visit    tick  origin  low high target  release  +8   +9")
    for p in result.visits:
        print(f"{p.index:5d} {p.time:7d} {p.origin:7d}   {p.low}    {p.high}      "
              f"{p.target}      {p.release}     {p.middle}   {p.written}")


if __name__ == "__main__":
    main()
