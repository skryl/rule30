"""A fixed 193-site all-time detector attached to either five-state register."""

from dataclasses import dataclass
from functools import lru_cache

from research.general.lamp_stop import borrow_dock, quint, quint_binary, quint_merge
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.restart.hidden_tile_restart import _inverse
from research.hidden_tile.turn.hidden_tile_turn import MARKER


def time(n, binary=False):
    """Delivery time into the terminal, before the absolute detector fires."""
    return 70*n+5 if binary else 30*n+7


def origin(n, binary=False):
    """East endpoint of the initial register."""
    return borrow_dock.port(time(n, binary)) + (28*n+9 if binary else 12*n+8)


@lru_cache(maxsize=4)
def endcap(d, polarity, binary):
    """West at delivery depends on length, register type and polarity only."""
    data = _inverse(borrow_dock.terminal(d).data, 1, "3" if polarity else "0")
    data += "1" if polarity else "0"
    if binary:
        return _inverse(data, 4, quint._clock(quint_binary.CARDS["0"][0][0])[:4])
    return _inverse(data+"0", 6, quint._clock(quint.CARDS["I"][0][0])[:6])


def install(program, state=0, *, binary=False, polarity=True, east="0"):
    reg = quint_binary if binary else quint_merge
    if state not in quint.IDENTITY or set(program) - set(reg.ACTIONS):
        raise ValueError("invalid state or program for register type")
    d = time(len(program), binary)
    west = quint._prepare(program, reg.CARDS, endcap(d, polarity, binary))
    data = west + quint._bits(reg.INITIAL[state])
    if borrow_dock.limit(d)+len(data) != origin(len(program), binary)+1:
        raise AssertionError("receiver alignment")
    return Row(data, borrow_dock.limit(d), "01", east)


@dataclass(frozen=True)
class Result:
    engine: str
    states: str
    input_bit: int
    date: int
    hits: tuple[int, ...]


def replay(program, state=0, *, binary=False, polarity=True, east="0", flip=None,
           scan=False, backend="auto"):
    """Sample the register, receiver input and absolute detector on one orbit.

    With scan=True check every tick through the tick following the scheduled
    report. The all-future condition is verified in Lean. A diagnostic flip
    happens just after sampling its designated tick and site.
    """
    reg = quint_binary if binary else quint_merge
    x = install(program, state, binary=binary, polarity=polarity, east=east)
    t = time(len(program), binary)
    j = origin(len(program), binary)
    date = borrow_dock.date(t)
    reads = [(reg.PERIOD*i, j+reg.DRIFT*i-13, 14) for i in range(len(program)+1)]
    port = (t, borrow_dock.port(t), 1)
    alarms = [(r, borrow_dock.SITE, len(MARKER))
              for r in range(0 if scan else date-1, date+2)]
    windows = sorted(reads+[port]+alarms)
    engine, raw = sample(x, windows, backend, flip=flip)
    values = dict(zip(windows, raw, strict=True))
    keys = {quint._bits(word): str(i) for i, word in enumerate(reg.INITIAL)}
    states = "".join(keys.get(values[k], "?") for k in reads)
    hits = tuple(k[0] for k in alarms if values[k] == MARKER)
    return Result(engine, states, int(values[port]), date, hits)


if __name__ == "__main__":
    from argparse import ArgumentParser
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("program", help="IPQE letters or a binary instruction string")
    cli.add_argument("--state", choices=quint.IDENTITY, type=int, default=0)
    cli.add_argument("--binary", action="store_true")
    cli.add_argument("--invert", action="store_true", help="report the complementary class")
    cli.add_argument("--east", default="0")
    cli.add_argument("--scan", action="store_true", help="check every tick through date+1")
    cli.add_argument("--flip", nargs=2, type=int, metavar=("TICK", "SITE"))
    args = cli.parse_args()
    print("initial register ends at", origin(len(args.program), args.binary))
    print(replay(args.program, args.state, binary=args.binary, polarity=not args.invert,
                 east=args.east, scan=args.scan, flip=args.flip))
