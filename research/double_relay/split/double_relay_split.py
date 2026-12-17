"""Two independent Rule 30 countdowns with a live one-cell X input."""
import argparse
from typing import NamedTuple

from research.double_relay.balance.double_relay_balance import UPPER, _western
from research.double_relay.joint.double_relay_joint import Observation, PAIR, _natural
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row, binary

SITE = 9
ALARM = "00001"


class Result(NamedTuple):
    first: int | None
    checked_through: int
    live: tuple
    gates: tuple


class Gates(NamedTuple):
    tick: int
    zero_x: int
    zero_y: int
    strict: int
    xor: int
    either: int


def seed(x, y, *, tail=""):
    """X occupies sites 20 and above. Y occupies all sites below 20."""
    if not _natural(x) or not _natural(y):
        raise ValueError("expected two natural counters")
    left = _western(y, 35+1536*y)+f"{UPPER:b}"[::-1]+"0"*(PAIR*y)
    right = "0"*(PAIR*x)+"1"+binary(tail)
    return Row(left+right, -35-2048*y, "10", "0")


def inspect(row, limit):
    """Decode both registers and the PC with one common spatial bound."""
    if not _natural(limit) or not limit:
        raise ValueError("need a positive search limit")

    def distance(start, direction):
        for d in range(limit+1):
            if row[start+direction*d]:
                return d
        raise ValueError("no marker within search limit")

    d = distance(18, -1)
    y = (d+2)//PAIR
    if d % PAIR in (1, 510):
        if row[17] ^ row[20]:
            return "last", 0, y
        return "second", distance(21, 1)//PAIR, y
    return "first", distance(20, 1)//PAIR, y


def location(s, t):
    """Insert a shorter countdown with nominal contact tick 512*s."""
    if not _natural(s) or not _natural(t) or t > PAIR*s+7:
        raise ValueError("need a natural target and a tick through its first report")
    return t, 20+PAIR*s-t


def replay(x, y, *, tail="", quiet=64, edit=None, backend="auto"):
    """Replay the entire unedited run or the suffix after a live X edit.

    edit=(s,t) toggles one bit at tick t. The marker for x remains in place.
    The replay resumes each row-only observation at the next boundary.
    """
    row = seed(x, y, tail=tail)
    if not _natural(quiet):
        raise ValueError("need a natural quiet horizon")
    s, t = (x, 0) if edit is None else edit
    flip = None
    if edit is not None:
        flip = location(s, t)
        if s >= x or t > PAIR*min(s, y):
            raise ValueError("need a shorter X head before or at its first terminal checkpoint")
    limit = max(PAIR*x, PAIR*y+1)
    start = 18-limit
    passes = range((t+PAIR-1)//PAIR, min(s, y)+1)
    windows = [(PAIR*i+d, start, 22+limit-start) for i in passes for d in (0, 1, 2)]
    _, data = sample(row, windows, backend=backend, flip=flip)
    live, gates = [], []
    for n, i in enumerate(passes):
        tick = PAIR*i
        before, after, later = data[3*n:3*n+3]
        # orbits.sample extracts a tick before applying its diagnostic flip.
        if flip and tick == t:
            pos = flip[1]-start
            if before[pos] != "0":
                raise AssertionError("expected a blank insertion site")
            before = before[:pos]+"1"+before[pos+1:]
        a, b, c = (Row(word, start) for word in (before, after, later))
        live.append(Observation(tick, *inspect(a, limit)))
        live.append(Observation(tick+1, *inspect(b, limit)))
        gate = Gates(tick, a[20], a[19], b[19], b[20], c[18])
        p, q = int(i == s), int(i == y)
        if gate != (tick, p, q, p & (1-q), p ^ q, p | q):
            raise AssertionError("unexpected physical gate outputs")
        gates.append(gate)
    expected = PAIR*s+7 if s < y else None
    through = PAIR*y+13+quiet if expected is None else expected
    _, hit = first(row, ALARM, through, backend=backend, site=SITE, flip=flip)
    if hit != expected:
        raise AssertionError("wrong first stationary report")
    return Result(hit, through, tuple(live), tuple(gates))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--tail", default="")
    parser.add_argument("--quiet", type=int, default=64)
    parser.add_argument("--edit", type=int, nargs=2, metavar=("SHORTER_X", "TICK"))
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    try:
        result = replay(**vars(args))
        for value in result.live:
            print(*value)
        for gate in result.gates:
            print(gate)
        print("First report", result.first, "checked through", result.checked_through)
    except ValueError as exc:
        parser.error(str(exc))
