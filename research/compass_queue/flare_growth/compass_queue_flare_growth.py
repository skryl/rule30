"""Exact Queue launch arithmetic for arbitrarily many growing generations.

Source replays and integer checks only. A full ordinary Rule 30 run is
already impractical at depth zero. See CompassQueueFlareGrowthResult
for the actual Rule 30 detector theorem.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import launch
from research.general.rule30.rule30 import Program, binary

PROGRAM = Program(("101010", "0100", "", ""))
P = 1 << len("".join(PROGRAM.rules))


def tape(depth, b):
    if depth < 0 or b not in (0, 1):
        raise ValueError("expected a nonnegative depth and a bit")
    return "1000"*(1 << depth)+"0"+str(int(b))+"00"


def decode(word):
    binary(word)
    if len(word) < 8:
        return None
    d = (len(word)//4-1).bit_length()-1
    b = int(word[-3])
    return (d, b) if word == tape(d, b) else None


def steps(d):
    return 6*3**(d+1)+4*d+5-4*(1 << (d+1))


def series(n):
    """The Queue body rank of n repeated 10 pairs."""
    return 38*((1 << (6*n))-1)//63


def weight(d, b):
    if b:
        return 295+512*series(3*(3**(d+1)//2+1))
    extra = (steps(d)-3)//4-((1 << d)+1)
    return 5+8*series(3*(1 << d)+extra+1)


@dataclass(frozen=True)
class Schedule:
    depth: int
    steps: int
    opening: int
    pin: int
    positive_alarm: int


def schedule(word):
    """None denotes the fixed silent fallback, as in Growth.checked."""
    z = decode(word)
    if z is None:
        return None
    d, b = z
    k = steps(d)
    n = (weight(d, b) << (3*k))-launch(0, word)
    t = P*n
    return Schedule(d, k, t, 159+104*t, 315+209*t)


def generations(depth):
    """Positive branch. Yield complete initial and generated words."""
    start = 0
    for i in range(depth+1):
        groups = (1 << (depth-i))*3**i
        word = ("1000" if i == 0 else "1010")*groups+"0100"
        yield start, word
        start += len(word)
    yield start, "10"*3**(depth+1)+"0100"


def replay(depth, b):
    word = tape(depth, b)
    s = schedule(word)
    check = dict(generations(depth)) if b else {}
    mark = None
    for i, (phase, v) in enumerate(PROGRAM.states(word, s.steps)):
        if i in check and (phase, v) != (0, check[i]):
            raise AssertionError(("generation boundary", i, phase))
        if phase == 3 and v.startswith("1") and mark is None:
            mark = i
        if not b and i >= len(word) and phase == 0:
            r = (i-len(word))//4
            if v != "10"*(3*(1 << depth)+r):
                raise AssertionError(("growth", r))
    if i != s.steps or phase != 3 or mark != (s.steps if b else None):
        raise AssertionError(("wrong first mark", mark))
    if launch(3*i, v)-launch(0, word) != s.opening//P:
        raise AssertionError("selected launch rank mismatch")
    return s


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, default=3)
    args = parser.parse_args()
    for d in range(args.depth+1):
        for b in range(2):
            s = replay(d, b)
            print(f"depth {d}, bit {b}, commands {s.steps}, "
                  f"physical opening uses {s.opening.bit_length()} binary digits")
