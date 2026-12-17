"""Two unbounded Rule 30 counter heads and a stationary signed comparison."""
import argparse
from functools import lru_cache
from typing import NamedTuple

from research.double_relay.contact.double_relay_contact import SHARD
from research.double_relay.joint.double_relay_joint import Observation, STOCK, _natural
from research.double_relay.orbit.double_relay_orbit import _advance
from research.general.orbits.orbits import first, sample
from research.general.rule30.rule30 import Row

BASE = 0x75E4D9E6D784F1
UPPER = STOCK+8
ALARM = "00101"
SITE = 12


class Result(NamedTuple):
    first: int | None
    checked_through: int
    taps: tuple
    live: tuple


def _basis(d):
    return BASE >> (35-d) & 1 if d <= 35 else 1-d % 2


@lru_cache(maxsize=1)
def _drive():
    """Two eastern columns over one whole 512-tick cycle, early bits low."""
    u = UPPER
    a = b = 0
    for t in range(512):
        a |= (u & 1) << t
        b |= (u >> 1 & 1) << t
        u ^= u >> 1 | u >> 2
    if u != UPPER:
        raise AssertionError("upper controller did not return")
    return a.to_bytes(64, "little"), b.to_bytes(64, "little")


def _western(y, width):
    """First width negative rays of the inverse phase, in site order.

    Compute whole temporal columns from the right. The terminal bit and
    the two neighboring columns give all earlier bits by suffix XOR.
    """
    if not y:
        return "".join(str(_basis(d)) for d in range(width, 0, -1))
    near, far = (int.from_bytes(block*y, "little") for block in _drive())
    ticks = 512*y
    mask = (1 << ticks)-1
    result = bytearray(width)
    for d in range(1, width+1):
        v = (near | far) | (_basis(d) << ticks)
        shift = 1
        while shift <= ticks:
            v ^= v >> shift
            shift *= 2
        near, far = v & mask, near
        result[width-d] = 48+(near & 1)
    return result.decode("ascii")


def seed(x, y):
    """One independent inverse load of Y and one placement of the X head."""
    if not _natural(x) or not _natural(y):
        raise ValueError("expected two natural counters")
    extent = 35+1536*y
    bank = _western(y, extent)
    if int(bank[:10][::-1], 2) not in (0xF1, 0x171):
        raise AssertionError("lost western signature")
    data = bank+f"{UPPER:b}"[::-1]+"0"*(1024*x)+f"{SHARD:048b}"[::-1]
    return Row(data, -extent-512*x, "10", "0")


@lru_cache(maxsize=128)
def tap(i):
    """Return the zero-based index, with tap 0 at ray -1."""
    if not _natural(i):
        raise ValueError("expected a natural tap number")
    width = 16
    while True:
        a = _western(0, width)
        b = _western(1 << i, width)
        for j, (p, q) in enumerate(zip(reversed(a), reversed(b))):
            if p != q:
                return j
        if width >= 35+(1536 << i):
            raise AssertionError("missing dyadic discrepancy")
        width *= 2


@lru_cache(maxsize=4096)
def _reference(y, i, late):
    width = tap(i)+1
    block = int(_western(y, width)[::-1], 2) | UPPER << width
    return _advance(block, 2 if late else 0) & 1


def inspect(row, limit, width):
    """Read a boundary without knowing its date. Y is given modulo 2**width."""
    if not _natural(width) or width < 1 or not _natural(limit):
        raise ValueError("need a positive precision and natural search limit")
    d = next(i for i in range(limit+1) if row[20+i])
    anchor = 2 if d == 2 else -d
    late = not row[anchor+4]
    pc = ("last" if row[anchor+20] else "second") if late else "first"
    y = 0
    for i in range(width):
        if row[anchor-tap(i)-1] != _reference(y, i, late):
            y += 1 << i
    return pc, d//512, y


def delay(d):
    if not _natural(d) or d == 0:
        raise ValueError("need a nonzero absolute difference")
    return 13+tap((d & -d).bit_length()-1)


def location(x, t, i):
    if not all(map(_natural, (x, t, i))) or t > 512*x+13+i:
        raise ValueError("expected a nonnegative intervention up to the crossing")
    return t, t-512*x-1-i


def release(x, t, i, *, backend="auto"):
    flip = location(x, t, i)
    due = 512*x+13+i
    _, hit = first(seed(x, x), ALARM, due, site=SITE, flip=flip, backend=backend)
    if t < due and hit != due:
        raise AssertionError("missed first release")
    # orbits.first samples the current tick before applying an intervention.
    if t == due:
        _, (word,) = sample(seed(x, x), [(t, SITE, 5)], backend=backend)
        if word != "10101" or hit is not None:
            raise AssertionError("bad pre-edit detector")
        return due
    return hit


def replay(x, y, *, width=4, quiet=32, backend="auto"):
    row = seed(x, y)
    if not _natural(width) or width < 1 or not _natural(quiet):
        raise ValueError("need positive width and a natural quiet observation length")
    indices = tuple(map(tap, range(width)))
    limit = 512*x+2
    start = -limit-indices[-1]-1
    ticks = [512*i+p for i in range(min(x, y)+1) for p in (0, 2)]
    windows = [(t, start, limit+23-start) for t in ticks]
    _, data = sample(row, windows, backend=backend)
    live = tuple(Observation(t, *inspect(Row(v, start), limit, width))
                 for t, v in zip(ticks, data))
    expected = None if x == y else 512*x+delay(abs(x-y))
    through = 512*x+13+quiet if expected is None else expected
    _, hit = first(row, ALARM, through, site=SITE, backend=backend)
    if hit != expected:
        raise AssertionError("wrong stationary report")
    return Result(hit, through, indices, live)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int)
    parser.add_argument("y", type=int)
    parser.add_argument("--width", type=int, default=4)
    parser.add_argument("--quiet", type=int, default=32)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    try:
        result = replay(**vars(args))
        print("Tap indices", result.taps)
        for value in result.live:
            print(*value)
        print("First report", result.first, "checked through", result.checked_through)
    except ValueError as exc:
        parser.error(str(exc))
