"""Ordinary 10 writes and a generated 100 on a fixed 22-tick Queue.

The payload u supplies independent a0 slots. The two endings 1 and
10 use one common scheduled gate. Materializing the ordinary Rule 30
patch is expensive even at one payload bit. The schedule and algebraic
ray check can be run independently.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.compass_queue.flare.compass_queue_flare import bit
from research.compass_queue.flare_focus.compass_queue_flare_focus import KEYS, Origin, _inverse, tap, upper
from research.compass_queue.flare_prefix.compass_queue_flare_prefix import LEFT
from research.compass.tally.compass_tally import evolve
from research.general.orbits.orbits import sample
from research.quick_stop.binary.quick_stop_binary import age
from research.general.rule30.rule30 import Program, Row, binary

PROGRAM = Program(("10", "100"))
SEED = Origin(Row("101", 0, LEFT), 0, 3, 2)
PULSE = "01111011111"


def tape(u, ending):
    if ending not in ("1", "10"):
        raise ValueError("ending must be 1 or 10")
    return "".join(b+"0" for b in binary(u))+ending


@dataclass(frozen=True)
class Schedule:
    prior_writes: int
    writer: int
    step: int
    rank: int
    result: str
    strobes: int
    due: int
    pin: int
    first_break: int
    start: int


def schedule(u):
    """Same for both endings. No generated commands are run."""
    v = tape(u, "1")
    k = len(v)+1
    s = u.count("1")
    result = "0"+"10"*s+"100"
    n = age(k, result)-age(0, v)
    t = 22*n
    p = 159+104*t
    start = 9+143*((p-t-10*t-32-9)//143)
    return Schedule(s+1, k-1, k, k+len(result), result, n, t, p, 314+209*t, start)


def commands(u, ending, extra=0):
    v = tape(u, ending)
    s = schedule(u)
    if extra < 0:
        raise ValueError("negative extra steps")
    for i, (phase, w) in enumerate(PROGRAM.states(v, s.step+extra)):
        yield 22*(age(i, w)-age(0, v)), phase, w


@lru_cache(maxsize=64)
def calibration(k, rank):
    """One interval bisection per intervening rank."""
    if not 0 <= k <= rank or not rank:
        raise ValueError("require 0 <= k <= rank and a positive rank")
    phase = 3 << (rank-1)

    def f(a):
        return upper(SEED, rank, a+phase) & 1

    a = 0
    for j in reversed(range(k, rank)):
        mid = a+(1 << j)
        if f(mid) == f(a):
            a = mid
    if not f(a):
        a += 1 << rank
    if not f(a) or f(a+(1 << k)):
        raise AssertionError("the two ages were not separated")
    return a


def ray(u, ending):
    """Initial packed upper half-line from tap(rank), low site first."""
    s = schedule(u)
    K = s.rank
    A = age(0, tape(u, "1"))+11*s.strobes
    lead = (3 << (K-1))+(A << (K+1))-A
    e = age(0, tape(u, ending))
    return upper(SEED, K, calibration(s.step, K)+lead+e)


def verify_ray(u):
    s = schedule(u)
    period = 2 << s.rank
    hot = ray(u, "1")
    cold = ray(u, "10")
    final = evolve(hot, 2*((11*s.strobes) % period))
    ordinary = evolve(hot, 2*((11*(s.strobes-(1 << s.rank))) % period))
    other = evolve(cold, 2*((11*s.strobes) % period))
    if final != ordinary ^ 1 or not final & 1 or other & 1:
        raise AssertionError("the final digit is not a reporting 100")
    return final, ordinary, other


def packet(width):
    """The destination below the moving data tap, including its key."""
    return "".join(bit(37+i+17) for i in range(-width, -17))+f"{KEYS[1]:017b}"[::-1]


def encode(u, ending):
    """Exactly the finite patch in Dispatch.code, between two fixed tails."""
    s = schedule(u)
    top = ray(u, ending)
    width = s.pin-s.due-s.start
    z = top
    highs = bytearray()
    for _ in range(s.due):
        highs.append(z & 3)
        z = evolve(z, 1)
    y = int(packet(width)[::-1], 2)
    for pair in reversed(highs):
        y = _inverse(y, width, pair)
    size = width+3-tap(SEED, s.rank)
    data = f"{y | (top << width):0{size}b}"[::-1]
    return Row(data, s.start, LEFT)


def verify(u, ending, backend="auto", through_break=False, flip=False):
    """Recompute the opening on the actual Rule 30 row.

    If through_break is enabled, compare every sample at site two
    through the possible break date. A flip applies after the tick's
    observation and affects only the diagnostic trajectory.
    """
    s = schedule(u)
    x = encode(u, ending)
    width = s.pin-s.due-s.start
    edge = s.pin-s.due-tap(SEED, s.rank)
    headers = [(t, edge+t, 5) for t, _, _ in commands(u, ending) if t <= s.due]
    windows = headers+[(s.due, s.pin-width, width+1)]
    if through_break:
        windows += [(t, 2, 1) for t in range(s.first_break+1)]
        windows.sort()
    actual, rows = sample(x, windows, backend, flip=(s.due, s.pin) if flip else None)
    column = []
    for (_, i, w), bits in zip(windows, rows):
        if i == 2:
            column.append(bits)
        elif w == 5:
            if bits != "10100":
                raise AssertionError("the raw header has changed")
        elif bits != packet(width)+str(int(ending == "1")):
            raise AssertionError("the prepared key or data bit failed")
    if through_break:
        first = next((t for t, v in enumerate(column) if v != PULSE[t % 11]), None)
        if first != (s.first_break if (ending == "1") != flip else None):
            raise AssertionError(f"unexpected first clock disagreement at {first}")
    return actual, s.start, len(x.data)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("u", nargs="?", default="")
    p.add_argument("--ray", action="store_true")
    p.add_argument("--replay", choices=("1", "10"))
    p.add_argument("--through-break", action="store_true")
    p.add_argument("--flip", action="store_true")
    args = p.parse_args()
    print(schedule(args.u))
    for ending in ("1", "10"):
        print(ending, list(commands(args.u, ending, int(ending == "10"))))
    if args.ray:
        print("100, ordinary reference, companion", *map(hex, verify_ray(args.u)))
    if args.replay:
        print(verify(args.u, args.replay, through_break=args.through_break, flip=args.flip))
