"""Delayed two-input Rule 30 gate with a common western controller.

All four starting rows share a single precomputed rail. The upper data
are independent single-cell inputs and an arbitrary more distant tail.
"""
from functools import lru_cache
from typing import NamedTuple

from research.double_relay_bobbin_track.quiet_anchor_fork.double_relay_bobbin_track_quiet_anchor_fork import Fork, TWO, history
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row


def depth(k):
    if k < 0:
        raise ValueError("negative stage")
    return 16+4*k


def seed(k, a, b, z=0):
    n = depth(k)
    if (a, b) not in TWO or z < 0:
        raise ValueError("expected two bits and a nonnegative tail")
    return 2 | (a << (2*n-9)) | (b << (2*n-2)) | (z << (2*n+1))


@lru_cache(maxsize=8)
def common(k, d):
    """Compile only the two-site oscillator, without any input data."""
    f = Fork(2, depth(k), d)
    base = f.cone()
    return Row(base.data[:f.east(0)-base.start], base.start)


def board(k, d, a, b, z=0):
    host = common(k, d)
    data = format(seed(k, a, b, z), f"0{2*depth(k)+1}b")[::-1]
    return Row(host.data+data, host.start)


class Record(NamedTuple):
    inputs: tuple
    operands: tuple
    launch: tuple
    raw: int
    due: int
    first: tuple


def replay(k, d, a, b, z=0, backend="auto"):
    """Check every pre-launch key and each live operand intervention."""
    n = depth(k)
    spec = Fork(2, n, d)
    row = board(k, d, a, b, z)
    j = spec.split
    pins = j+n-9, j+n-2
    if tuple(row[i] for i in pins) != (a, b):
        raise AssertionError("misplaced inputs")
    windows = [(t, spec.east(t), 2) for t in range(n)]
    windows.append((n-1, j-1, 3))
    _, before = sample(row, windows, backend)
    effective = tuple((int(w[0]), int("1" in w)) for w in before[:-1])
    if effective != history(2, n) or before[-1] != f"1{1-b}{a}":
        raise AssertionError("unshielded input or wrong operands")
    alarms = []
    for r, s in TWO:
        flips = [(n-1, i) for i, on in ((j+1, r), (j, s)) if on]
        windows = [(t, spec.west(t), 1) for t in range(n, n+d+1)]
        _, cable = sample(row, windows, backend, flips=flips)
        value = (1 ^ a ^ r) & (b ^ s)
        if cable != [str(value)]*(d+1):
            raise AssertionError("wrong live gate or cable")
        _, fired = first(row, "01", spec.due+64, backend, flips=flips)
        if fired != (spec.due if value else None):
            raise AssertionError("wrong stationary alarm")
        alarms.append(fired)
    return Record(pins, (n-1, j-1, before[-1]), (n, j), (1-a) & b, spec.due, tuple(alarms))


if __name__ == "__main__":
    for a, b in TWO:
        print(a, b, replay(5, 12, a, b, z=0xBABE))
