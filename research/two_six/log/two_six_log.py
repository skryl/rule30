"""Three-bit, append-only two-counter histories on one Rule 30 orbit.

The standard format stores the program. Passing an explicit table to an
observer selects the smaller headerless format for quantitative experiments.
The executable's ray cap controls its exponential column storage.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.two_ray.overview.two_ray import State, validate
from research.two_ray.overview.two_ray_columns import Orbit
from research.two_ray.short.two_ray_short import install as short
from research.two_ray.overview.two_ray_stored import decode, program
from research.two_six.overview.two_six import gate, initial, select, step

DEFAULT_RAYS = 24


class LimitError(ValueError):
    """The executable lacks room for a requested column or comparison."""


class Record(NamedTuple):
    pc: int
    digits: tuple


def symbols(z):
    q, digits = z
    return (6,)*(q+1)+tuple(digits)


def bits(ds):
    return tuple((d >> j) & 1 for d in ds for j in range(3))


def encode(table, z, stored=True):
    return (program(table) if stored else ())+bits(symbols(z)+(7,))


def _room(needed, limit):
    if needed > limit:
        raise LimitError(f"need {needed} rays, configured limit {limit}")


def install(table, state, stored=True, max_rays=DEFAULT_RAYS):
    """Construct only the initial word on blank tails."""
    validate(table, state)
    data = encode(table, initial(table, state), stored)
    _room(len(data), max_rays)
    return short(data)


def parse(ds, size):
    """Recover all complete records. Incomplete or illegal input is rejected."""
    i = 0
    records = []
    while i < len(ds):
        start = i
        while i < len(ds) and ds[i] == 6:
            i += 1
        q = i-start-1
        start = i
        while i < len(ds) and 0 <= ds[i] < 6:
            i += 1
        if not 0 <= q < size or start == i:
            raise ValueError("malformed label or missing digits")
        records.append(Record(q, tuple(ds[start:i])))
    if not records:
        raise ValueError("empty log")
    return records


def audit(table, ds):
    """Check neighbors locally, without turning the digits into a number."""
    try:
        records = parse(ds, len(table))
    except ValueError:
        return None
    for a, b in zip(records, records[1:]):
        if step(table, a) != b:
            return None
    return records[0], records[-1]


class Stream:
    def __init__(self, row, table=None, max_rays=DEFAULT_RAYS):
        self.orbit = Orbit(int(row.data, 2))
        self.table = table
        self.max_rays = max_rays

    def header(self, t, checking=False):
        if self.table is not None:
            return tuple(self.table), 0
        size = 1
        while True:
            if checking and size*(2+2*size)+9 > self.orbit.width+2*t+1:
                return (), 0
            _room(size, self.max_rays)
            if self.orbit.digit(t, size-1):
                break
            size += 1
        n = size*(2+2*size)
        _room(n, self.max_rays)
        return decode(self.orbit.word(t, n)), n

    def letter(self, t, i):
        _room(i+3, self.max_rays)
        return sum(self.orbit.digit(t, i+k) << k for k in range(3))

    def payload(self, t, offset):
        ds = []
        while True:
            d = self.letter(t, offset+3*len(ds))
            if d == 7:
                return tuple(ds)
            ds.append(d)

    def append(self, t, i, d):
        """Replace the current 7 by d and the next letter by a new 7."""
        if not 0 <= d < 7 or self.letter(t, i) != 7:
            raise ValueError("invalid append")
        _room(i+6, self.max_rays)
        for j, bit in enumerate(bits((d, 7)), i):
            if self.orbit.digit(t, j) != bit:
                t += 1 << j
        return t

    def dispatch(self, t):
        """Read source neighbors on the *updated* orbit throughout the sweep."""
        table, offset = self.header(t)
        ds = self.payload(t, offset)
        q, old = parse(ds, len(table))[-1]
        width = len(old)
        end = offset+3*len(ds)
        i = end-3*width
        target, mode = select(table, q, self.letter(t, i))
        _room(end+3*(target+width+3), self.max_rays)
        for _ in range(target+1):
            t = self.append(t, end, 6)
            end += 3
        previous = 0
        for k in range(width):
            digit = self.letter(t, i)
            higher = self.letter(t, i+3) if k+1 < width else 0
            t = self.append(t, end, gate(mode, previous, digit, higher))
            i += 3
            end += 3
            previous = digit
        return self.append(t, end, gate(mode, previous, 0, 0))


def support(row, tick, backend="auto"):
    """Full moving support from rightmost through leftmost one, in that order."""
    if tick < 0:
        raise ValueError("negative time")
    _, (word,) = sample(row, [(tick, row.start-tick, len(row.data)+2*tick)], backend)
    return word[::-1]


def observe(v, table=None, max_rays=DEFAULT_RAYS):
    """Check a single complete support word without an instruction date.

    In stored mode only v is needed. Reconstruct the root independently
    and compare at the age forced by the observed and initial widths.
    """
    if not binary(v) or v[0] != "1" or v[-1] != "1":
        return False
    s = Stream(Row(v[::-1], 15-len(v)), table, max_rays)
    p, offset = s.header(0, checking=True)
    if not p:
        return False
    ds = []
    while True:
        i = offset+3*len(ds)
        if i+2 >= len(v):
            return False
        _room(i+3, max_rays)
        if s.orbit.distance(i+2) >= len(v):
            return False
        d = s.letter(0, i)
        if not ds and d != 6:
            return False
        if d == 7:
            break
        ds.append(d)
    endpoints = audit(p, ds)
    if endpoints is None or p[endpoints[1].pc][0] != "halt":
        return False
    record = encode(p, endpoints[0], table is None)
    _room(len(record), max_rays)
    root = short(record)
    gap = len(v)-len(root.data)
    return gap >= 0 and gap%2 == 0 and support(root, gap//2) == v


def replay(table, state, steps, stored=True, max_rays=DEFAULT_RAYS):
    """Cross-check the physical path against an independent source state."""
    if steps < 0:
        raise ValueError("negative step count")
    row = install(table, state, stored, max_rays)
    s = Stream(row, None if stored else table, max_rays)
    t = 0
    past = ()
    for k in range(steps+1):
        actual, offset = s.header(t)
        word = s.payload(t, offset)
        records = parse(word, len(actual))
        if tuple(table) != actual or tuple(records[:-1]) != past:
            raise AssertionError(("lost header or history", k, t))
        live = records[-1]
        value = sum(d*6**i for i, d in enumerate(live.digits))
        if live.pc != state.pc or value != (1 << state.x)*3**state.y:
            raise AssertionError(("incorrect current record", k, live, state))
        yield t, state, live, offset+3*(len(word)+1)
        if k == steps or table[state.pc][0] == "halt":
            return
        t = s.dispatch(t)
        past = tuple(records)
        state = state.step(table)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--operation", choices=("incX", "incY", "decX", "decY", "halt"),
                   default="incX")
    p.add_argument("--bare", action="store_true",
                   help="use the smaller external-table format")
    p.add_argument("--steps", type=int, default=1)
    p.add_argument("--max-rays", type=int, default=DEFAULT_RAYS)
    args = p.parse_args()
    if args.operation == "halt":
        table = (("halt",),)
    elif args.operation.startswith("inc"):
        table = ((args.operation, 0),)
    else:
        table = ((args.operation, 0, 1), ("halt",))
    for t, s, live, rays in replay(table, State(0, 0, 0), args.steps,
                                   not args.bare, args.max_rays):
        print(t, s, live.digits, "rays", rays)


if __name__ == "__main__":
    main()
