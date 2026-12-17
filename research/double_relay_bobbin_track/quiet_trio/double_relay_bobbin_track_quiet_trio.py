"""Three single-cell probes for the Track clock, with independent retries.

The calibration runs only on the adjacent pair. All three probe times
and locations are fixed before the first probe. The physical replay can
use a dyadic period to skip full orbits of the observed rays, or evolve
every tick with literal=True.
"""

from functools import lru_cache
from typing import NamedTuple

from research.double_relay_bobbin_track.quiet.double_relay_bobbin_track_quiet import age, number
from research.double_relay.bobbin_weave.double_relay_bobbin_weave import encode, track
from research.general.rule30.rule30 import binary
from research.track.beacon.track_beacon import distance, walk


class Probe(NamedTuple):
    rank: int
    tick: int
    site: int
    high: bool


def across(f):
    """A zero that sees shifts 2, 4 and either 8 or 1 as highs."""
    return next(i for i in range(80) if not f(i) and f(i+2) and f(i+4)
                and (f(i+8) or f(i+1)))


def _short(f):
    return next(i for i in range(96) if not f(i) and f(i+1) and f(i+2))


@lru_cache(maxsize=16)
def layout(k):
    """Return three (tap rank, shift) pairs independent of input."""
    if k < 0:
        raise ValueError("negative command index")

    def profile(b, d):
        rank = k+1+b+d
        j = distance(rank)

        @lru_cache(maxsize=None)
        def at(i):
            age = (i << (k+1+b)) % (2 << rank)
            return (walk(3, age) >> j) & 1

        return at

    top = profile(5, 4)
    c = across(top)
    gap = 2 if top(c+8) else 5
    b = _short(profile(3, gap))
    a = _short(profile(0, 2))
    return ((k+3, a), (k+4+gap, 8*b), (k+10, 32*c))


def read(tape, rules, k, misses=(0, 0, 0), *, start=0, lost=lambda i: 0,
         literal=False):
    """Read k command bits before three diagnostic sites on the same row.

    The default uses a common observed period. Literal replay is intended
    for small ages and early commands because its cost is exponential.
    """
    tape = binary(tape)
    if len(misses) != 3 or min(misses) < 0 or not rules:
        raise ValueError("need three nonnegative skip counts and a table")
    sites = layout(k)
    mask = (1 << (k+11))-1

    def time(t):
        return t if literal else t & mask

    installed = walk(3, time(age(0, tape)))

    def sample(t, rank):
        return bool((walk(installed, time(t)) >> distance(rank)) & 1)

    extent = len(tape)
    elapsed = previous = late = 0
    for i in range(k):
        drop = lost(i)
        if drop < 0:
            raise ValueError("negative command loss")
        late += drop
        date = elapsed + (1 << i) + (late << (i+2))
        if date <= previous:
            raise ArithmeticError("out-of-order command")
        previous = date
        high = sample(date, i+1)
        app = rules[(start+i) % len(rules)] if high else ""
        elapsed += ((1 if high else 3) << i) + (number(app) << (extent+1))
        extent += len(app)
    result = []
    slot = late
    for (rank, shift), drop in zip(sites, misses):
        slot += drop
        tick = elapsed + ((8189 + 2*shift + 8192*slot) << k)
        if tick <= previous:
            raise ArithmeticError("out-of-order probe")
        previous = tick
        result.append(Probe(rank, tick, tick-distance(rank), sample(tick, rank)))
        slot += 1
    return tuple(result)


def verify(payload, word, k, **options):
    """Compare a genuine Track launch to an independent sticky CTS."""
    if not payload or k % 4 != 2:
        raise ValueError("need nonempty payload and command 2 modulo 4")
    rules = track(payload).program.rules
    tape = encode(word)
    probes = read(tape, rules, k, **options)
    for i in range(k+6):
        if tape:
            app = rules[i % 8] if tape[0] == "1" else ""
            tape = tape[1:] + app
    if (not any(p.high for p in probes)) != (not tape):
        raise AssertionError((word, k, tape, probes))
    return probes


def main():
    payload = "00100"
    for w in ("0", "1", ""):
        print(f"Input {w!r}, command 2")
        for probe in verify(payload, w, 2, literal=True):
            print(probe)
    print("Moving one initial pulse through all ten positions")
    rules = track(payload).program.rules
    for i in range(10):
        probes = read("0"*(i+2)+"1"+"0"*(15-i), rules, 2, literal=True)
        print(i, "".join(str(int(p.high)) for p in probes))


if __name__ == "__main__":
    main()
