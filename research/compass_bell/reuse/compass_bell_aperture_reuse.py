"""Two gates share one recovered operand and drive the same 01 detector."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.watch.far.watch_far import commands, pack
from research.watch.program.watch_program import STABLE, WALL
from research.watch.store.watch_store import left_cone

TEXT = bytes.maketrans(b"\0\1", b"01")


def encode(n, x, y, z, *, full=True):
    """Compile the row with one literal site for each of x,y,z."""
    if n < 0 or any(b not in (0, 1) for b in (x, y, z)):
        raise ValueError("expected a nonnegative distance and three bits")
    d = 2*n+1
    width = 155*(3*d+15) if full else 60*n+181
    rail = left_cone(commands(d, ""), width)[::-1].translate(TEXT).decode()
    word = pack(d+2, 0x53d | x << 7 | y << 1 | z << 9)
    return Row(rail+f"{word:b}"[::-1], 1-width, WALL.translate(TEXT).decode(), "0")


@dataclass(frozen=True)
class Trace:
    backend: str
    offset: int
    stage_one: tuple
    stage_two: int
    coincidence: str
    gate: int
    answer: int
    first: int | None
    through: int


def replay(n, x, y, z, backend="auto", *, change="", full=False):
    """The first six ticks support either, both or no diagnostic switches."""
    if change not in ("", "a", "b", "ab", "x"):
        raise ValueError("expected a, b, ab, x or no change")
    row = encode(n, x, y, z, full=full)
    offset = 25 + 24*n
    through = 60*n+180
    state = int(row.data[::-1], 2)
    zero = -row.start

    def read(i):
        return state >> (zero + offset + i) & 1

    if (read(19), read(13), read(21)) != (x, y, z):
        raise AssertionError("wrong literal locations")
    for t in range(6):
        if t == 2 and read(18) != 1:
            raise AssertionError("expected the constant before recovery")
        if t == 3:
            if (read(16), read(18)) != (x ^ y, x):
                raise AssertionError("first comparison or recovered literal")
            if change in ("a", "ab", "x"):
                state ^= 1 << (zero+offset+(18 if change == "x" else 16))
            one = read(16), read(18)
        if state >> zero & 3 == 2:
            raise AssertionError(("early alarm", t))
        state = (state << 1) ^ (state | (state >> 1))

    if read(21) != (1 ^ one[1] ^ z):
        raise AssertionError("second comparison did not use the recovered literal")
    if "b" in change:
        state ^= 1 << (zero+offset+21)
    two = read(21)

    # Trim the six western sites which could depend on discarded cells.
    # The remainder contains the exact cone of all subsequent observations.
    rest = Row(f"{state >> 6:b}"[::-1], row.start+6)
    windows = [(t, 0, 3) for t in range(through-6+1)]
    windows += [(2, offset+17, 3), (3, offset+18, 1), (through-6, 1, 13)]
    windows.sort()
    device, values = sample(rest, windows, backend)
    observations = dict(zip(windows, values))
    coincidence = observations[2, offset+17, 3]
    gate = int(observations[3, offset+18, 1])
    output = through-60
    answer = int(observations[output-6, 0, 3][2])
    first = next((t+6 for t in range(through-6+1) if
                  observations[t, 0, 3][:2] == "01"), None)
    terminal = int(observations[through-6, 1, 13][::-1], 2)
    if change != "x":
        if coincidence != f"1{one[0]}{two}" or gate != 1-(one[0] | two):
            raise AssertionError((coincidence, gate, one, two))
        expected = gate
    else:
        expected = int(x == y and (not x or z))
    if answer != expected or first != (output+1 if expected else None):
        raise AssertionError((answer, first, expected))
    if not expected and terminal not in STABLE:
        raise AssertionError(("no certified silent prefix", terminal))
    return Trace(device, offset, one, two, coincidence, gate, answer, first, through)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("xyz", choices=[f"{i:03b}" for i in range(8)])
    parser.add_argument("--change", choices=["a", "b", "ab", "x"], default="")
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    print(replay(args.n, *map(int, args.xyz), args.backend, change=args.change, full=args.full))
