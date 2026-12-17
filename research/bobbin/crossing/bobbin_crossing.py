"""Replay the leading 38 cells of the three-cell alarm experiment."""

from __future__ import annotations

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import cache

from research.bobbin.pin.bobbin_pin import HEADER, launch, step, walk

BIRTH = 131_328
RETURN = 4_722_432
OPEN = BIRTH - 154
PERIOD = 8_192
FIRST = 20_971_776
WIDTH = 38
ALARM = 0b110  # Read low bit first, in site order 0, 1, 2.


def stage(a: int, b: int) -> int:
    """Literal inputs at offsets 4 and 6 on a fixed 38-cell prefix."""
    return 215_769_620_009 + 16 * (1 - a) + 64 * b


@cache
def initial(a: int, b: int) -> int:
    """Recover the time-zero prefix by its verified cycle."""
    q = stage(a, b)
    if walk(q, PERIOD // 2) != q ^ 1:
        raise AssertionError("rank-four period failed")
    x = walk(q, -OPEN % PERIOD)
    if x >> 18 != HEADER:
        raise AssertionError("incorrect launch header")
    return x


@dataclass(frozen=True)
class Replay:
    due: int
    birth: int
    head_time: int
    head: int
    words: tuple[int, ...]

    @property
    def first(self) -> int | None:
        """First 011 through the appointment, including its tick."""
        if ALARM in self.words:
            return self.due - WIDTH + 1 + self.words.index(ALARM)
        return None


def replay(a: int, b: int, extra: int = 0, edit: int | None = None,
           literal: bool = False) -> Replay:
    """Advance by Rule 30 on the moving half-line starting at tap four.

    Its least significant cell sits at absolute site t - due. This exact
    projection sees the complete alarm through due. A one-cell change there
    persists as a single-bit difference in this projection. Later 11 silence
    uses the full western wall proof in Lean.
    """
    due = FIRST + PERIOD * extra
    if extra < 0 or (edit is not None and not 0 <= edit <= due):
        raise ValueError("use a nonnegative extra delay and an edit through due")
    head_time = launch(a, b, 3)[0]
    dates = {BIRTH, head_time, due - WIDTH + 1}
    if edit is not None:
        dates.add(edit)
    x = initial(a, b)
    last = 0
    taps: dict[int, int] = {}
    words = []
    for t in sorted(dates | set(range(due - WIDTH + 1, due + 1))):
        delay = t - last
        x = walk(x, delay if literal else delay % PERIOD)
        if t == edit:
            x ^= 1
        if t in (BIRTH, head_time):
            taps[t] = x & 1
        if t >= due - WIDTH + 1:
            words.append((x >> (due - t)) & 7)
        last = t
    return Replay(due, taps[BIRTH], head_time, taps[head_time], tuple(words))


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", choices=("00", "01", "10", "11"), nargs="?", default="11")
    parser.add_argument("--extra", type=int, default=0, help="add this many 8192-tick cycles")
    parser.add_argument("--edit", type=int, help="flip the rank-four cell at this tick")
    parser.add_argument("--literal", action="store_true", help="do every Rule 30 update")
    args = parser.parse_args()
    a, b = map(int, args.input)
    r = replay(a, b, args.extra, args.edit, args.literal)
    if args.edit is not None:
        print("Diagnostic flip at tick", args.edit, "site", args.edit - r.due)
    for t, value in ((BIRTH, r.birth), (r.head_time, r.head)):
        print("Rank four at tick", t, "site", t - r.due, "=", value)
    print("Alarm word at", r.due, "=", f"{r.words[-1]:03b}"[::-1])
    if r.first is not None:
        print("First 011 at", r.first)
    elif args.edit is None:
        print("No 011 through the appointment. Lean proves continued silence.")
    else:
        print("No 011 through the appointment. Later behavior unchecked.")


if __name__ == "__main__":
    main()
