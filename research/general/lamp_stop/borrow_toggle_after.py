"""A stationary arithmetic alarm with a conditional register-program continuation."""

from argparse import ArgumentParser
from functools import lru_cache
from typing import NamedTuple

from research.general.lamp_stop import borrow_toggle_roll as roll
from research.general.lamp_stop import borrow_toggle_station as station
from research.general.lamp_stop import borrow_toggle_write as write
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.restart.hidden_tile_restart import PIN, _inverse

BRIDGE = 81
SPAN = 97
CORE = roll.bits(0x68, 7)
JOIN = roll.bits(0x3BA7, 16)


class Result(NamedTuple):
    engine: str
    arrival: int
    first: int | None
    reports: tuple[int, ...]
    register: str | None


@lru_cache(maxsize=2)
def west(mode, k, fixed, script, state):
    """Use one silent reference for the four inputs, never their live values."""
    if not PIN.is_file():
        raise RuntimeError("build hidden_tile_pin for the stationary installation")
    target = write.install(script, state)
    date, _, _ = station.terms(mode, k, fixed)
    clock = station.drive(int(mode == "nand"), date+BRIDGE)
    lower = _inverse("1"+target.data, BRIDGE, clock[date:])
    return _inverse(lower, date, clock[:date])


def layout(mode, x, y, script, state=0, *, k=0, fixed=False):
    date, _, _ = station.terms(mode, k, fixed)
    trail = roll.layout(x, y, 0, "111")
    patch = west(mode, k, fixed, script, state)
    return Row(patch+trail.data, -date-len(patch), "01", trail.right)


def fires(word):
    """One time-independent predicate, tested on all successive rows."""
    return ((station.fires(word) and word[44] == "0" and word[61:68] == CORE
             and word[81:97] == JOIN) or word[44:72] == write.WORD)


def replay(mode, x, y, script, state=0, *, k=0, fixed=False, extra=0, backend="auto"):
    """Check every tick through the program plus an optional extra interval.

    A hit at the first branch ends the contract. On that branch no register
    interpretation is attached to any subsequent row.
    """
    if extra < 0:
        raise ValueError("negative extra interval")
    row = layout(mode, x, y, script, state, k=k, fixed=fixed)
    date = station.terms(mode, k, fixed)[0]
    start = date+BRIDGE
    end = start+write.PERIOD*len(script)
    engine, words = sample(row, ((t, 0, SPAN) for t in range(end+extra+1)), backend)
    hits = tuple(t for t, word in enumerate(words) if fires(word))
    first = hits[0] if hits else None
    register = None
    if first is None or first > date:
        register = "".join(words[t][61] for t in range(start, end+1, write.PERIOD))
    return Result(engine, date, first, hits, register)


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("mode", choices=("or", "nand"))
    cli.add_argument("x", type=int, choices=(0, 1))
    cli.add_argument("y", type=int, choices=(0, 1))
    command = cli.add_mutually_exclusive_group(required=True)
    command.add_argument("--script", help="H hold, F flip, 0 or 1 write, R read")
    command.add_argument("--less", type=int, nargs=3, metavar=("WIDTH", "A", "B"),
                         help="test A < B on the continuation")
    cli.add_argument("--state", type=int, choices=(0, 1), default=0)
    cli.add_argument("--delay", type=int, default=0)
    cli.add_argument("--fixed", action="store_true")
    cli.add_argument("--extra", type=int, default=0)
    args = cli.parse_args()
    if args.less is not None and args.state:
        cli.error("--less needs a zero initial borrow")
    program = (args.script if args.less is None else
               write.block(*args.less, subtract=True)+"R")
    print("continuation", program, flush=True)
    print(replay(args.mode, args.x, args.y, program, args.state,
                 k=args.delay, fixed=args.fixed, extra=args.extra))
