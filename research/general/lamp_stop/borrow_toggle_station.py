"""A common stationary detector wired to the last arithmetic output."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.lamp_stop import borrow_toggle_roll as roll
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.restart.hidden_tile_restart import PIN, _inverse

SITE = 1-roll.CYCLE
SIGN = roll.bits(0x59, 8)


class Result(NamedTuple):
    engine: str
    arrival: int
    first: int | None
    high_cell: int
    last: str


def index(mode, k, fixed=False):
    if mode not in ("or", "nand") or k < 0:
        raise ValueError("expected or or nand and a nonnegative delay")
    c = int(mode == "nand")
    return 4*(5*k+2*c if fixed else k)+2*c+1


def terms(mode, k, fixed=False):
    date = 1+roll.CYCLE*index(mode, k, fixed)
    return date, 4-(date-3), 5-(date-3)


def drive(c, date):
    """Boundary pair of the single fixed reference, independent of both inputs."""
    ref = roll.layout(c, c, 0, "111")
    z = int((ref.data+ref.right)[::-1], 2)
    if len(ref.data+ref.right) != 224:
        raise RuntimeError("wrong header width")
    commands = bytearray(date)
    mask = (1 << 224)-1
    for tick in range(date):
        commands[tick] = 48+(z & 3)
        w = z | (((z >> 204) & 3) << 224)
        z = (w ^ ((w >> 1) | (w >> 2))) & mask
    return commands.decode("ascii")


@lru_cache(maxsize=2)
def west(mode, k, fixed=False):
    if not PIN.is_file():
        raise RuntimeError("build hidden_tile_pin for long stationary installations")
    date, _, _ = terms(mode, k, fixed)
    raw = _inverse("10", date, drive(int(mode == "nand"), date))
    if raw[:2] != "10":
        raise RuntimeError("western stock lost its checkerboard phase")
    return raw[2:]


def layout(mode, x, y, k=0, *, fixed=False):
    date, _, _ = terms(mode, k, fixed)
    tail = roll.layout(x, y, 0, "111")
    return Row(west(mode, k, fixed)+tail.data, -4*date, "01", tail.right)


def fires(word):
    """The only observed sites are zero, 12–19 and 32."""
    return word[0] == "0" and word[12:20] == SIGN and word[32] == "0"


def replay(mode, x, y, k=0, *, fixed=False, extra=33, flip=False, backend="auto"):
    """Check every tick through the arrival plus extra post-arrival ticks."""
    if extra < 0:
        raise ValueError("negative extra interval")
    row = layout(mode, x, y, k, fixed=fixed)
    date, _, _ = terms(mode, k, fixed)
    launch = date-roll.CYCLE
    windows = [(t, 0, 33) for t in range(date+extra+1)]
    windows.insert(launch, (launch, SITE, 1))
    edit = (launch, SITE) if flip else None
    name, words = sample(row, windows, backend, flip=edit)
    high = words.pop(launch)
    first = next((t for t, word in enumerate(words) if fires(word)), None)
    return Result(name, date, first, int(high), "".join(w[0] for w in words[date:]))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("mode", choices=("or", "nand"))
    cli.add_argument("x", type=int, choices=(0, 1))
    cli.add_argument("y", type=int, choices=(0, 1))
    cli.add_argument("--delay", type=int, default=0)
    cli.add_argument("--fixed", action="store_true")
    cli.add_argument("--flip", action="store_true")
    args = cli.parse_args()
    print("date and literal sites", *terms(args.mode, args.delay, args.fixed), flush=True)
    print(replay(args.mode, args.x, args.y, args.delay, fixed=args.fixed, flip=args.flip))
