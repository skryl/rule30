"""Tick replay of the auxiliary moving mirror for Penta Toll Station.

The two straight shifts are evaluated on their characteristics. The
isolated marker moves or waits by one local decision on each tick.
"""
from argparse import ArgumentParser
from typing import NamedTuple

P = 69537
GO, WAIT, COPY, PRIOR = range(4)


def color(D, N, v):
    if v < 8:
        return WAIT
    q, r = divmod(v, P*D)
    if q < N:
        return GO
    odd = (q-N) % 2
    if r == 0:
        return PRIOR if odd else COPY
    return WAIT if r < P+1-2*odd else GO


class Hit(NamedTuple):
    tick: int
    offset: int
    source: int
    bit: int
    returned: int


def trace(D, N, raw, end):
    if D < 2 or D % 2 or N < 1 or end < 0:
        raise ValueError("need even D >= 2, positive N and nonnegative horizon")
    x = 0
    for t in range(end+1):
        mark = color(D, N, t+x)
        if mark == GO:
            x += 1
        elif mark == COPY or mark == PRIOR:
            sent = t-x-int(mark == PRIOR)
            yield Hit(t, x, sent, raw(sent), t+x)


def replay(D, N, bits):
    if not bits or set(bits) - {"0", "1"}:
        raise ValueError("need a nonempty bit string")

    def raw(t):
        k, phase = divmod(t, P)
        if k < len(bits):
            return int(bits[k]) ^ int(phase != 8)
        return 1

    end = P*D*(N+len(bits)-1)
    return [h for h in trace(D, N, raw, end) if h.returned <= end]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("bits", nargs="?", default="10011")
    parser.add_argument("--factor", type=int, default=2)
    parser.add_argument("--delay", type=int, default=1)
    args = parser.parse_args()
    for hit in replay(args.factor, args.delay, args.bits):
        print(hit)
