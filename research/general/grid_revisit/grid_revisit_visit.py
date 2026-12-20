"""Two independent unbounded counts on one twelve-tick Rule 30 boundary.

The fixed receiver first clocks the west operand 17 times. Each subsequent
visit subtracts one east and adds one west. The eastern zero contact changes
the latch but a finite selection of ordinary raw cells still determines the
western value to any requested precision.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.bobbin.relay.bobbin_relay_rail_twenty_three_saturate import (
    BEAT, HEAD, PLATE, code,
)
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


Q = "200212201220"
Z = "2012221212121212020"


def feed(x: int, word: str) -> int:
    """The action of a chronological list of incoming effective pairs."""
    for trit in word:
        x ^= (x << 1) | (x << 2) | ((1 << int(trit)) - 1)
    return x


def side(q: int, b: int, a: int) -> int:
    """Finite western field in increasing ray order, low bit first."""
    if a < 0:
        raise ValueError("negative western count")
    x = code(q, b) | 32
    for _ in range(a):
        x = feed(x, Q)
    return x


def port(i: int) -> int:
    return 308 + 20*i


def time(j: int) -> int:
    return 204 + 12*j


def input(i: int, a: int, q: int, b: int) -> Row:
    if i < 0:
        raise ValueError("negative eastern count")
    data = f"{side(q,b,a):b}" + PLATE[::-1] + BEAT[::-1]*i + f"{HEAD[1]:016b}"
    return Row(data, 1-len(data))


@lru_cache(maxsize=256)
def taps(q: int, b: int, d: int) -> tuple[int, ...]:
    """The first ray changed by 1, 2, 4, ... clock visits.

    Each finite prefix evolves autonomously. Extend it only if that power
    of two first changes a ray beyond the prefix already tried.
    """
    if d < 0:
        raise ValueError("negative precision")
    if not d:
        return ()
    start = side(q, b, 0)
    width = 64
    while True:
        x = start
        bits = []
        mask = (1 << width) - 1
        for j in range(1, (1 << (d-1)) + 1):
            x = feed(x, Q) & mask
            if j & (j-1):
                continue
            delta = x ^ start
            if delta == 0:
                break
            bits.append((delta & -delta).bit_length()-1)
        else:
            return tuple(bits)
        width *= 2


def decode(q: int, b: int, d: int, raw: int, closing=False) -> int:
    """External binary readout. The orbit and underflow have no decoder."""
    value = 0
    rays = taps(q, b, d)
    if not rays:
        return 0
    mask = (1 << (rays[-1]+1))-1
    y = side(q, b, 0)
    for j, r in enumerate(rays):
        current = feed(y, Z[:12]) if closing else y
        if (current ^ raw) >> r & 1:
            value |= 1 << j
            if j+1 < d:
                for _ in range(1 << j):
                    y = feed(y, Q) & mask
    return value


@dataclass(frozen=True)
class Visit:
    tick: int
    western: int
    zero: int


@dataclass(frozen=True)
class Report:
    original: int
    visits: tuple[Visit, ...]
    after: int
    high: int
    rewrite: int
    parity: int


def replay(i: int, a: int, q=2, b=0, *, d=8, backend="auto", flip=False):
    """Read physical windows from a single forward orbit, with optional trial.

    With q=2,b=0 the final three samples are digit 3, its complemented
    decrement update and complemented parity. The intervention changes
    only the high digit at the read, after recording its value.
    """
    row = input(i, a, q, b)
    n = port(i)
    width = max(taps(q, b, d), default=0)+1
    requests = [(0, 1-n-width, width)]
    for j in range(i+1):
        t = time(j)
        requests.extend(((t, t+1-n-width, width), (t+6, t+6-n-1, 1)))
    change = (t+8, t-n) if flip else None
    requests.extend(((t+8, t-n, 1), (t+9, t+1-n, 1),
                     (t+12, t+13-n-width, width), (t+14, t+6-n, 1)))
    engine, words = sample(row, requests, backend, flip=change)
    original = decode(q, b, d, int(words[0], 2))
    visits = tuple(Visit(time(j), decode(q, b, d, int(words[1+2*j], 2)),
                         int(words[2+2*j])) for j in range(i+1))
    after = decode(q, b, d, int(words[-2], 2), closing=True)
    return engine, Report(original, visits, after, int(words[-4]),
                          int(words[-3]), int(words[-1]))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--east", type=int, default=6)
    parser.add_argument("--west", type=int, default=17)
    parser.add_argument("--precision", type=int, default=8)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    engine, r = replay(args.east, args.west, d=args.precision, backend=args.backend)
    print("runner", engine, "initial west", r.original)
    for j, visit in enumerate(r.visits):
        print("east remaining", args.east-j, visit)
    print("after exit", r.after, "digit 3", r.high,
          "controlled update", r.rewrite, "complemented parity", r.parity)


if __name__ == "__main__":
    main()
