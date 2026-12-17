"""Recover the initial program from one support and check a sparse halt path.

A second view of each physical ray compensates for the support width,
making the initial program and input readable on every later row. No
candidate root or elapsed time is sent to the observer. The reference
backend uses exponential memory in its largest requested ray index.
"""

from argparse import ArgumentParser
from typing import NamedTuple

from research.general.rule30.rule30 import binary
from research.two_ray.overview.two_ray import State
from research.two_ray.overview.two_ray_columns import Orbit, marker
from research.two_ray.short.two_ray_short import install as short
from research.two_ray.overview.two_ray_stored import decode
from research.two_six.overview.two_six import gate, initial, select
from research.two_six.log.two_six_log import DEFAULT_RAYS, LimitError, Record, Stream, _room, encode, parse


class Slice(NamedTuple):
    pc: int
    start: int
    size: int


class Pilot(NamedTuple):
    table: tuple
    offset: int
    root: Record


def rephase(word):
    """Only the phase changes, not the finite installation width."""
    width = marker.distance(len(word)-1)+2
    return marker.word(marker.phase(word)+width//2, len(word))


def install(table, state, stored=True, max_rays=DEFAULT_RAYS):
    """Return the short physical row and bounded boot delay."""
    word = encode(table, initial(table, state), stored)
    _room(len(word), max_rays)
    row = short(rephase(word))
    period = 1 << len(word)
    return row, period-((len(row.data)-1)//2) % period


def recover(orbit, table=None, max_rays=DEFAULT_RAYS):
    """Read pilot rays at their compensated residues, independently of age."""
    def bit(i):
        _room(i+1, max_rays)
        return orbit.digit(-(orbit.width//2), i)

    offset = 0
    if table is None:
        m = 0
        while not bit(m):
            m += 1
            if m > orbit.width:
                raise ValueError("missing table size")
        offset = (m+1)*(4+2*m)
        _room(offset, max_rays)
        table = decode(tuple(bit(i) for i in range(offset)))
    letters = []
    for j in range(orbit.width+1):
        d = sum(bit(offset+3*j+b) << b for b in range(3))
        if d == 7:
            records = parse(letters, len(table))
            if len(records) != 1:
                raise ValueError("expected one pilot record")
            return Pilot(tuple(table), offset, records[0])
        letters.append(d)
    raise ValueError("missing pilot terminator")


def cone(table, root, at, fuel, *, stop_at_halt=False):
    """Return required prefix lengths for an accepting path, or None.

    `at(i)` is a random-access letter reader starting after the ROM.
    Labels determine all record starts. A missing marker ends the path.
    The arithmetic check never scans an entire high field to find a label.
    The optional early variant stops on a halt or an incomplete record.
    """
    rows = []
    pos = 0
    size = len(root.digits)
    for _ in range(fuel):
        if at(pos) != 6:
            break
        q = 0
        while q < len(table)-1 and at(pos+q+1) == 6:
            q += 1
        rows.append(Slice(q, pos+q+1, size))
        if stop_at_halt and (table[q][0] == "halt" or at(pos+q+1) >= 6):
            break
        pos += q+1+size
        size += 1

    if not rows or rows[0].pc != root.pc or table[rows[-1].pc][0] != "halt":
        return None

    def digit(row, i):
        return at(row.start+i) if 0 <= i < row.size else 0

    needs = [0]*len(rows)
    for j in range(len(rows)-2, -1, -1):
        a, b = rows[j:j+2]
        test = table[a.pc][0].startswith("dec")
        target, mode = select(table, a.pc, digit(a, 0) if test else 0)
        if target != b.pc:
            return None
        division = mode in ("half", "third")
        k = needs[j+1]
        needs[j] = max(int(test), k+division)
        # Above the end of b the source and destination gates are zero.
        for i in range(min(k, b.size)):
            low = digit(a, i-1) if mode in ("twice", "triple") else 0
            high = digit(a, i+1) if division else 0
            if gate(mode, low, digit(a, i), high) != digit(b, i):
                return None

    for j in range(min(needs[0], len(root.digits))):
        if digit(rows[0], j) != root.digits[j]:
            return None
    return tuple(needs)


def inspect(orbit, table=None, max_rays=DEFAULT_RAYS):
    """Inspect the current support. The only external-table mode is --bare."""
    program, offset, root = recover(orbit, table, max_rays)

    def at(i):
        a = offset+3*i
        _room(a+3, max_rays)
        return sum(orbit.digit(0, a+j) << j for j in range(3))

    return cone(program, root, at, orbit.width)


def observe(v, table=None, max_rays=DEFAULT_RAYS):
    """One right-to-left finite support word, including both terminal ones."""
    try:
        if not binary(v) or v[0] != "1" or v[-1] != "1":
            return False
        current = Orbit.projected(len(v)-1, lambda j: int(v[j]))
        return inspect(current, table, max_rays) is not None
    except LimitError:
        raise
    except ValueError:
        return False


def projected(orbit, t):
    """Obtain a current board from its width and lazily queried raw cells."""
    if t < 0:
        raise ValueError("negative tick")
    return Orbit.projected(orbit.width+2*t, lambda j: orbit.bit(t, j))


def replay(table, state, steps, stored=True, max_rays=DEFAULT_RAYS):
    """Verify independent source evolution and read pilots at each checkpoint."""
    if steps < 0:
        raise ValueError("negative step count")
    row, t = install(table, state, stored, max_rays)
    external = None if stored else table
    stream = Stream(row, external, max_rays)
    root = Record(*initial(table, state))
    for n in range(steps+1):
        current = projected(stream.orbit, t)
        live, offset, seen = recover(current, external, max_rays)
        if tuple(table) != live or seen != root:
            raise AssertionError(("pilot", t, live, seen))
        ds = stream.payload(t, offset)
        active = parse(ds, len(table))[-1]
        value = sum(d*6**i for i, d in enumerate(active.digits))
        if active.pc != state.pc or value != (1 << state.x)*3**state.y:
            raise AssertionError(("active", t, active, state))
        demand = inspect(current, external, max_rays)
        if (demand is not None) != (table[state.pc][0] == "halt"):
            raise AssertionError(("cone", t, state, demand))
        yield t, state, demand
        if n == steps or demand is not None:
            return
        t = stream.dispatch(t)
        state = state.step(table)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bare", action="store_true",
                        help="use a small externally supplied decrement table")
    args = parser.parse_args()
    table = (("decX", 0, 1), ("halt",)) if args.bare else (("halt",),)
    for t, state, needs in replay(table, State(0, 0, 0), 1, not args.bare):
        print(t, state, "digit demand", needs)


if __name__ == "__main__":
    main()
