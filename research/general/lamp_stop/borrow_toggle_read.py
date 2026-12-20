"""Stationary HOLD, FLIP and non-destructive conditional READ."""

from dataclasses import dataclass

from research.general.lamp_stop import borrow_toggle as toggle
from research.general.orbits.orbits import sample

CODE = {"H": "000", "F": "010", "R": "110"}
PERIOD = 288
SITE = -36
WORD = "0010101011000111100110000100"


def instructions(script):
    try:
        return "".join(CODE[op] for op in script)
    except KeyError as exc:
        raise ValueError("expected H, F or R") from exc


@dataclass(frozen=True)
class Result:
    engine: str
    register: str
    reports: tuple[int, ...]


def replay(script, state=0, *, extra=0, east="0", backend="auto", flip=None, closed=False):
    """Observe every tick of the raw detector and the actual register.

    With closed=True the program ends on a fixed checkerboard. Otherwise
    sample an infinite HOLD continuation, constructing only its finite cone.
    Set extra to scan more idle ticks. An optional diagnostic flip acts
    just after the specified tick's measurements.
    """
    if extra < 0:
        raise ValueError("negative extra time")
    tail = "" if closed else "0"*(extra//96+2)
    row = toggle.install(instructions(script)+tail, state, east=east, closed=closed)
    end = PERIOD*len(script)
    engine, words = sample(row, [(t, SITE, 28) for t in range(end+extra+1)], backend, flip=flip)
    states = "".join(w[toggle.REGISTER-SITE] for w in words[:end+1:PERIOD])
    return Result(engine, states, tuple(t for t, w in enumerate(words) if w == WORD))


if __name__ == "__main__":
    from argparse import ArgumentParser
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("script", help="H for hold, F for flip, R for conditional read")
    cli.add_argument("--state", choices=(0, 1), type=int, default=0)
    cli.add_argument("--east", default="0")
    cli.add_argument("--extra", type=int, default=0)
    cli.add_argument("--flip", nargs=2, type=int, metavar=("TICK", "SITE"))
    cli.add_argument("--closed", action="store_true", help="end the program on a checkerboard")
    args = cli.parse_args()
    print(replay(args.script, args.state, east=args.east, extra=args.extra,
                 flip=args.flip, closed=args.closed))
