"""Stationary trit control on an exact Rule 30 cone."""

from dataclasses import dataclass
from typing import Iterable, Sequence

from research.compass.overview.compass import stock
from research.general.orbits.orbits import sample
from research.general.packets.relay import packed
from research.general.rule30.rule30 import Row
from research.watch_head.fork.watch_head_fork import undo

PERIOD = 404
CODE = (38156294, 5687143, 39241575)
NEXT = ((1, 2, 0), (2, 1, 0), (2, 1, 1))
RAW = (2, 3415, 1394519)
LATER = (2, 8, 35)
INITIAL = (9783126, 9784663, 9783127)
WORDS = (235, 145, 144, 45, 189, 108, 46, 109, 190, 178, 97, 93, 138, 219,
         135, 90, 50, 194, 177, 94, 96, 91, 192, 48, 139, 140, 221)
LEAD = "".join(str(stock(i)) for i in range(-406, -28))
EDGE = "".join(str(stock(-406, i) + 2 * stock(-405, i)) for i in range(PERIOD))


def emit(table: Sequence[int]) -> tuple[int, ...]:
    """Five commands implementing the table at all three incoming states."""
    if len(table) != 3 or any(t not in (0, 1, 2) for t in table):
        raise ValueError("expected three trits")
    a, b, c = table
    word = WORDS[9*a + 3*b + c]
    return tuple(word // 3**i % 3 for i in reversed(range(5)))


@dataclass(frozen=True)
class Branch:
    """A selected entry has two outcomes. The others follow cyclic order."""

    at: int
    off: int
    on: int
    other: int
    last: int

    def __post_init__(self):
        if any(t not in (0, 1, 2) for t in (self.at, self.off, self.on, self.other, self.last)):
            raise ValueError("expected trits")
        if self.off == self.on:
            raise ValueError("selected outcomes must differ")

    @property
    def reverse(self) -> bool:
        return self.other != self.last and self.on not in (self.other, self.last)

    def apply(self, pin: bool, state: int) -> int:
        return (self.on if pin else self.off, self.other, self.last)[(state-self.at) % 3]

    def commands(self, pin: bool) -> tuple[int, ...]:
        """Exactly one literal varies, at command five (zero based)."""
        low, high = (self.on, self.off) if self.reverse else (self.off, self.on)
        third = self.last if high == self.other else self.other
        before = tuple(2 if i == self.at else int(self.apply(False, i) == high)
                       for i in range(3))
        return emit(before) + (1 + (bool(pin) ^ self.reverse),) + emit((low, high, third))


def tape(keys: Sequence[int], backend: str = "auto") -> str:
    """The lower 404 cells per command. No state, outcome or trajectory input."""
    lower = ""
    for k in reversed(keys):
        if k not in (0, 1, 2):
            raise ValueError("expected a trit key")
        if lower:
            lower = undo(PERIOD, lower, EDGE, backend)
        lower += LEAD + f"{CODE[k]:026b}"[::-1]
    return lower


def install(lower: str, state: int, left: str = "0", right: str = "0") -> Row:
    if state not in (0, 1, 2):
        raise ValueError("expected a trit")
    return Row(lower + f"{INITIAL[state]:042b}"[::-1], -2-len(lower), left, right)


def trace(keys: Sequence[int], state: int, backend: str = "auto", *,
          left: str = "0", right: str = "0", flips: Iterable[int] = ()) -> list[int]:
    """Replay primitive turns on one row, checking both parts of each mode.

    The optional flip indices toggle site -3 just after the given primitive
    return. This diagnostic is defined on the reversal and merger commands.
    """
    row = install(tape(keys, backend), state, left, right)
    changes = set(flips)
    if any(i < 0 or i >= len(keys) or keys[i] == 0 for i in changes):
        raise ValueError("the pin requires a reversal or merger command")
    windows = []
    for i in range(len(keys)+1):
        t = PERIOD*i
        windows.extend(((t, -28, 48), (t+9, 7, 4), (t+18, 16, 6)))
    _, raw = sample(row, windows, backend, flips=[(PERIOD*i, -3) for i in sorted(changes)])
    out = []
    for i in range(len(keys)+1):
        block, one, two = raw[3*i:3*i+3]
        now = block[26:]
        q = 0 if now[0] == "0" else 1 + int(now[9])
        w = 2 + 10*q
        if (q != state or packed(now[:w]) != RAW[q]
                or packed((now[:2], one, two)[q]) != LATER[q]):
            raise AssertionError(f"wrong trit mode at return {i}")
        out.append(q)
        if i < len(keys):
            if block[:26] != f"{CODE[keys[i]]:026b}"[::-1]:
                raise AssertionError(f"wrong command at return {i}")
            key = 3-keys[i] if i in changes else keys[i]
            state = NEXT[key][q]
    return out
