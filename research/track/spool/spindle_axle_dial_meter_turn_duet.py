"""Replay the two coupled signed counters and read seven literal rays."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.track.spool import spindle_axle_dial_meter_turn_quart as quart
from research.track.spool.spindle_axle_dial_meter_guard import bits


PERIOD = 8*quart.STRIDE


class Data(NamedTuple):
    hi: int
    direction: int
    lo: int
    gate: int
    sign: int
    acc: int

    @property
    def carry(self):
        return self.hi ^ (self.direction & self.lo)

    @property
    def enabled(self):
        return self.gate ^ (self.direction & (1-self.lo))

    def step(self):
        """Reference transition. The physical simulation does not call this."""
        if self.carry and not self.enabled:
            result = -self.acc
        else:
            negative = self.sign if self.carry else self.lo & (self.direction | self.gate)
            result = self.acc + (1-2*negative)
        return self._replace(sign=self.sign ^ self.carry, acc=result % 4)


def board(state, west=""):
    """The supplied string ends at site 1. All omitted western cells are zero."""
    if any(b not in (0, 1) for b in state[:5]) or state.acc not in range(4):
        raise ValueError("expected five bits and one two-bit accumulator")
    if set(west) - {"0", "1"}:
        raise ValueError("expected binary western stock")
    x = quart.board("1010", 2*state.hi+state.lo, state.direction)
    prefix = bits(state.acc//2 + 2*(state.acc % 2) + 4*state.sign + 8*state.gate, 4)
    return Row(west+prefix+x.data, 2-len(west), x.left, x.right)


def decode(word):
    if len(word) != 7 or set(word) - {"0", "1"}:
        raise ValueError("expected exactly seven raw bits")
    ah, al, b, g, h, d, l = map(int, word)
    return Data(h, d, l, g, b, 2*ah+al)


def observe(row, last, *, backend="auto", flip=None):
    if last < 0:
        raise ValueError("negative return index")
    windows = [(PERIOD*k, PERIOD*k+2, 7) for k in range(last+1)]
    engine, words = sample(row, windows, backend=backend, flip=flip)
    return engine, [decode(raw) for raw in words]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", help="sites 2 through 8 from west to east, e.g. 1000110")
    parser.add_argument("--last", type=int, default=3)
    parser.add_argument("--flip-sign-at", type=int, help="diagnostic edit after sampling a return")
    args = parser.parse_args()
    start = board(decode(args.input))
    flip = None
    if args.flip_sign_at is not None:
        if not 0 <= args.flip_sign_at <= args.last:
            parser.error("edit outside observation interval")
        t = PERIOD*args.flip_sign_at
        flip = t, t+4
    engine, visits = observe(start, args.last, flip=flip)
    print(engine)
    print("tick H D L G B C")
    for k, record in enumerate(visits):
        print(PERIOD*k, *record)
