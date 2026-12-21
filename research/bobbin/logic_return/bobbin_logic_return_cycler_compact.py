"""Literal five-rule queue replay of the short divide, test and digit read."""

from argparse import ArgumentParser
from typing import NamedTuple

from .bobbin_logic_return import SLOTS, State, scan, sweep
from .bobbin_logic_return_cycler_twin import UNIT

INITIAL = "33120342231331133123340203342"
FINAL = "134112340234040140134013401401340144"
PATH = "43043111144104410433"
CODE = (
    "0010100", "1101000", "0100000", "0000110", "1000101",
    "0010010", "1100001", "0101000", "0001100", "1001001",
    "0010000", "1101011", "0100001", "0000011", "1000000",
    "0010111", "1100100", "0101010", "0000010", "1000010",
    "0011100", "1100000", "0100100", "0000000", "1000110",
)


class Report(NamedTuple):
    bits: int
    commands: int
    zero: bool
    phases: tuple[int, int]
    lights: str


def encode(n: int) -> str:
    """Binary seed with write cursor 4 and initial population 25*n+1."""
    if n < 0:
        raise ValueError("expected a nonnegative quotient")
    return "".join(SLOTS[int(c)] for c in UNIT * (25*n+1) + INITIAL) + "0000"


def decode(a: int, b: int) -> int:
    r = -a % 5
    offset = (1, 2, 4, 1, 0)[r]
    return 5 * ((3*(b-offset)) % 5) + r


def replay(n: int) -> Report:
    """Consume 24 complete generations, with no change of seed or phase."""
    word = encode(n)
    bits = len(word)
    t = 0
    for phase in PATH:
        assert (t+len(word)) % 5 == int(phase)
        t, word = sweep(t, word)
    assert scan(t, word) == State(4, tuple(map(int, UNIT*(2*n)+FINAL)))
    t, word = sweep(t, word)
    zero = word[2] == "1"
    a = (t+len(word)) % 5
    t, word = sweep(t, word)
    b = (t+len(word)) % 5
    t, word = sweep(t, word)
    first = "".join(word[i] for i in (2, 3, 7))
    t, word = sweep(t, word)
    lights = first + "".join(word[i] for i in (3, 7, 8, 13))
    assert zero == (n == 0)
    assert decode(a, b) == CODE.index(lights) == n % 25
    return Report(bits, t, zero, (a, b), lights)


def main() -> None:
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="*", type=int, default=[0, 1, 5, 24, 25])
    for n in parser.parse_args().n:
        print(n, replay(n))


if __name__ == "__main__":
    main()
