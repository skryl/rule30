"""Two physical transfers whose intervening launch is the first new 01."""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import product

from research.coupler.stripe_select.coupler_stripe_select_bank import (
    PROGRAM, TAPS, Put, field, seed,
)
from research.general.orbits.orbits import sample


@dataclass(frozen=True)
class Trip:
    tick: int
    bits: tuple
    first: int
    second: int
    middle: int
    output: int

    @property
    def spans(self):
        return self.first-self.tick-43, self.second-self.first-107002


def emit(data, j, t):
    """Read the copies in C,D following an actual 01 pair."""
    if data[j, t+1][5:7] != (0, 1):
        raise AssertionError(("missing 01", j, t))
    q = data[j, t][2]
    if data[j, t+2][5:] != (q, q, 1) or data[j, t+3][7] != 1-q:
        raise AssertionError(("missing command", j, t))
    return data[j, t+2][6]


def deliver(data, i, j, t):
    """Use the flight length and find the next departure in the raw fields."""
    u = t+(j-i-2)//2
    received, guard, old = data[j, u][:3]
    if received != emit(data, i, t) or guard:
        raise AssertionError(("missed contact", j, u))
    q = old ^ received
    if data[j, u+1][2] != q:
        raise AssertionError(("tap did not update", j, u))
    if data[j, u+2][5:7] == (0, 1):
        raise AssertionError(("wrong mode", j, u))
    if data[j, u+3][5:7] != (received & (1-old), 1-received):
        raise AssertionError(("wrong pair", j, u))
    v = next((k for k in range(u+1, u+6) if data[j, k+1][5:7] == (0, 1)), None)
    if v is None or emit(data, j, v) != q:
        raise AssertionError(("wrong first emission", j, u))
    return v, q


def trip(data, t):
    a, b, c = (data[j, t][2] for j in TAPS)
    if data[30, t-1][0] != 1 or data[118, t+43][2] != 1-b:
        raise AssertionError(("initial pulse or prior bit", t))
    v, p = deliver(data, 30, 118, t)
    if data[118, t+46][5] != a & b or p != 1 ^ a ^ b:
        raise AssertionError(("first result", t))
    end, q = deliver(data, 118, 214124, v)
    if data[214124, v+107002][2] != 1 ^ c ^ (a & b):
        raise AssertionError(("second prior bit", t))
    if q != c ^ (a | b):
        raise AssertionError(("last result", t))
    out = Trip(t, (a, b, c), v, end, p, q)
    if out.spans != (4 if a else 2, 2 if a != b else 5 if a else 3):
        raise AssertionError(("return times", t))
    return out


def replay(low=(0, 0), pin=1, rounds=2, backend="auto"):
    if len(low) != 2 or rounds < 1:
        raise ValueError("two lower bits and at least one round required")
    a, b = low
    # The terminal arrives at phase three. The final put compensates
    # for exactly one tick before the simultaneous phase-zero reading.
    word = (1-a, b ^ (1-a))
    code = PROGRAM+(Put(1, 0, word[0] & (1-word[1])),)
    src = seed(code, word, pin)
    t = field(code, word)[1]
    if t % 4 != 3:
        raise AssertionError("unexpected pulse phase")
    start = t+(-t) % 4+32
    times = range(start, start+32*rounds, 4)
    points = set()
    for k in times:
        for j in TAPS:
            points.add((j, k))
        for j, lo, hi in ((30, -1, 3), (118, 43, 50), (214124, 107047, 107057)):
            points.update((j, k+r) for r in range(lo, hi+1))
    keys = sorted(points, key=lambda z: (z[1], z[0]))
    engine, records = sample(src, [(u, j-u-2, 8) for j, u in keys], backend)
    data = {key: tuple(map(int, bits)) for key, bits in zip(keys, records, strict=True)}
    trips = tuple(trip(data, k) for k in times)
    if trips[0].bits != (a, b, pin):
        raise AssertionError("compensated load")
    if any(len({r.bits for r in trips[k:k+8]}) != 8 for k in range(len(trips)-7)):
        raise AssertionError("an input triple is missing")
    for left, right in zip(trips, trips[1:]):
        if left.second > right.second or ((left.second == right.second) !=
                                          (left.bits[:2] == (1, 1))):
            raise AssertionError("unexpected merge")
    return engine, trips


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--low", default="00")
    parser.add_argument("--pin", type=int, choices=(0, 1), default=1)
    parser.add_argument("--rounds", type=int, default=2)
    parser.add_argument("--all", action="store_true", help="also vary all three input pins")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    inputs = product(range(2), repeat=3) if args.all else [(*map(int, args.low), args.pin)]
    for a, b, c in inputs:
        engine, trips = replay((a, b), c, args.rounds, args.backend)
        print(engine, a, b, c)
        for row in trips:
            print(*row.bits, "at", row.tick, "first", row.first, row.middle,
                  "second", row.second, row.output, "delays", *row.spans)


if __name__ == "__main__":
    main()
