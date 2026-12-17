"""Call the site-16 data pin exactly one tick after a site-11 announcement."""

from dataclasses import dataclass
from functools import lru_cache

from research.double_relay_bobbin_track.solo_fence.double_relay_bobbin_track_solo_fence import (
    SITE, _column, _pilot, generated as reference,
)
from research.general.rule30.rule30 import Row


@dataclass(frozen=True)
class Visit:
    launch: int
    site: int
    due: int


@dataclass(frozen=True)
class Board:
    row: Row
    visits: tuple[Visit, ...]


def control(tick, k, pins):
    """Strict prelaunch moving histories, without the actual launched bit."""
    if not 7 <= k <= tick or len(pins) != 2:
        raise ValueError("expected two histories and at least seven original hops")
    if any(x < 0 or x.bit_length() > tick for x in pins):
        raise ValueError("histories must end before launch")
    a, b = pins
    a |= 1 << tick
    depth = tick-k
    base = tick+k-10
    mask = (1 << (base+6))-1
    west = []
    for d in range(depth+1, base+5):
        trial = _column(a, b, mask)
        if d == base:
            at, value = d+5, 0
        elif d > base:
            at, value = d, int(d == base+1)
        elif (d-depth) % 2:
            at, value = tick+(d-depth-1)//2, 0
        else:
            at, value = d, 1
        bit = value ^ (trial >> at & 1)
        west.append(str(bit))
        a, b = trial ^ (mask if bit else 0), a
    return "".join(west)


def assemble(east, stages):
    """Finite prefix for (pilot length, nominal distance to 11) pairs."""
    prefix, visits = "", []
    for span, k in stages:
        if span < 1 or k < 7:
            raise ValueError("need a pilot and at least seven nominal hops")
        depth = len(prefix)+span-1
        tick = depth+k
        prefix, pins = _pilot(prefix, east, depth, tick)
        prefix += control(tick, k, pins)
        if len(prefix) != tick+k-5:
            raise AssertionError("wrong western depth")
        visits.append(Visit(tick, SITE+k, len(prefix)))
    if not visits:
        raise ValueError("need at least one visit")
    # Include the first high of the following pilot.
    prefix, _ = _pilot(prefix, east, len(prefix), len(prefix)+1)
    return Board(Row(prefix[::-1]+east, SITE+1-len(prefix)), tuple(visits))


@lru_cache(maxsize=2)
def generated(word):
    """Reuse the short, whole-cycle-shifted generated command from Fence."""
    current, original = reference(word)
    f, = original.flights
    board = assemble("0"+word, [(f.tick-f.hops+1, f.hops)])
    return current, board


def replay(board, *, start=0, flip=None):
    """Receive on raw 000 only. The visit table is used for verification and edits."""
    if start < 0 or (flip is not None and flip not in range(len(board.visits))):
        raise ValueError("bad start or intervention")
    last = len(board.visits)-1 if flip is None else flip
    launches = {v.launch: (n, v.site) for n, v in enumerate(board.visits)}
    data, checks = [], []
    x = int(board.row.data[::-1], 2)
    low = 0
    for t in range(board.visits[last].due+1):
        offset = board.row.start+t
        if t in launches:
            n, site = launches[t]
            if flip == n:
                x ^= 1 << (site-offset)
            checks.append((board.visits[n].due, (x >> (site-offset)) & 1))
        if t >= start:
            # A constant-size listener with no access to the calendar.
            if low == 3:
                data.append((t, 1 ^ ((x >> (16-offset)) & 1)))
            low = 0 if (x >> (11-offset)) & 1 else min(3, low+1)
        x ^= (x >> 1) | (x >> 2)
    expected = [(t, b) for t, b in checks if t-3 >= start]
    if data != expected:
        raise AssertionError((data, expected))
    return data


if __name__ == "__main__":
    for word in ("1", "11"):
        tape, layout = generated(word)
        print(word, tape, layout.visits, replay(layout), "flipped", replay(layout, flip=0))
    sample = assemble("10101001", [(21, 20), (43, 34), (10, 65), (20, 128)])
    print("four visits", replay(sample))
