"""Generate a recurring register from eleven sites on a blank right half-line."""
import argparse
from dataclasses import dataclass

from research.general.recurrent.recurrent import DOCK, LEFT, _evolve
from research.general.recurrent_range.recurrent_range import SIZE, MODE, DATA, PERIOD
from research.general.rule30.rule30 import Row


LOAD = 7487
PATCH = "100110100"


def start(a, b):
    if a not in (0, 1) or b not in (0, 1):
        raise ValueError("expected two input bits")
    return Row(DOCK + PATCH + f"{int(a)}{int(b)}", -len(DOCK), LEFT)


@dataclass(frozen=True)
class State:
    tick: int
    origin: int
    word: int

    @property
    def bits(self):
        return tuple((self.word >> i) & 1 for i in (MODE, DATA))


def compare(u, v):
    """First differing coordinate in the moving frame, or None if equal."""
    d = u.word ^ v.word
    return (d & -d).bit_length()-1 if d else None


def replay(row, visits=7, width=25000, flip_first=False):
    """Direct simulation of one complete cone, no intermediate inputs.

    If requested, change only the result at site 9 on tick 1 of the
    comparison copy. This is a test of an early candidate signal.
    """
    if visits < 1 or width < SIZE:
        raise ValueError("need positive visits and width of at least 21,600")
    n = LOAD+PERIOD*(visits-1)
    lo, hi = -19*n, width-1+7*n
    x = int("".join(str(row[i]) for i in range(hi, lo-1, -1)), 2)
    x = _evolve(x, 1)
    if flip_first:
        x ^= 1 << (9-lo-1)
    mask = (1 << width) - 1
    for k in range(visits):
        m = LOAD+PERIOD*k
        x = _evolve(x, 13*PERIOD if k else 13*m-1)
        yield State(13*m, -6*m, (x >> (-19*m-lo)) & mask)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bits", help="inputs in order at sites 9 and 10")
    parser.add_argument("--visits", type=int, default=7)
    parser.add_argument("--width", type=int, default=25000)
    parser.add_argument("--flip-first", action="store_true",
                        help="compare after a single change at tick 1, site 9")
    args = parser.parse_args()
    if len(args.bits) != 2 or set(args.bits) - {"0", "1"}:
        parser.error("expected two bits")
    states = []
    print("  tick   mode site   data site   mode data   first difference from two visits ago")
    for state in replay(start(*map(int, args.bits)), args.visits, args.width, args.flip_first):
        first = compare(state, states[-2]) if len(states) >= 2 else None
        a, b = state.bits
        print(f"{state.tick:6d}  {state.origin+MODE:10d}  {state.origin+DATA:10d}"
              f"      {a}    {b}   {first if first is not None else '-'}")
        states.append(state)
