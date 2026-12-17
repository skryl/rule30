"""Two approaching bits, one fixed Steer plate, one site-73 detector."""
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.solo.watch_head_canal_solo import geometry, install
from research.watch_head_canal.welcome.watch_head_canal_welcome import PLATE, detect


@dataclass(frozen=True)
class Layout:
    tick: int
    port: int
    entry: int
    mark: int
    due: int


@lru_cache(maxsize=16)
def plate(m, n=0):
    """One inverse initialization per geometry. No data or trigger arguments."""
    if min(m, n) < 0:
        raise ValueError("nonnegative delay and placement required")
    tick = 2*m+4
    port, due = geometry(tick, n)
    entry = port-tick
    mark = entry+2*tick-2
    x = install(1, tick, n)
    return Layout(tick, port, entry, mark, due), x.data[:entry], x.left


def device(m, b, u, v, w, suffix="", tail="0", *, n=0):
    if any(a not in (0, 1) for a in (b, u, v, w)):
        raise ValueError("expected four bits")
    layout, west, left = plate(m, n)
    pins = "10"+str(int(b))+"0"*(layout.mark-layout.entry-3)
    face = "".join(str(int(a)) for a in (u, v, w))
    return Row(west+pins+face+binary(suffix), 0, left, tail)


def vote(b, u, v, w):
    return u if b else (1-u) & (v | w)


@dataclass(frozen=True)
class Report:
    layout: Layout
    first: int | None
    rails: tuple
    meeting: str
    delivery: str
    changes: tuple
    trip: str


def replay(m, b, u, v, w, suffix="", tail="0", *, n=0, edits=(), backend="auto"):
    """Edits (i, rail) flip just one physical site after the tick 2*i samples.

    Rail 0 moves right, rail 1 moves left. The v=1 mode admits arbitrary
    pairs at each even tick through 2*m. A single rail-0 diagnostic can
    also be made at 2*m+2, when it already contains b XOR u.
    """
    x = device(m, b, u, v, w, suffix, tail, n=n)
    d, _, _ = plate(m, n)
    edits = tuple(edits)
    changes = []
    actions = [[0, 0] for _ in range(m+2)]
    for i, side in edits:
        if side not in (0, 1) or not 0 <= i <= m+1:
            raise ValueError("bad rail or time")
        if not v or i > m:
            if len(edits) > 1 or side != 0:
                raise ValueError("this mode permits a single right-moving edit only")
        changes.append((2*i, d.mark-2*i if side else d.entry+2*i+2))
        actions[i][side] ^= 1
    changes.sort()
    tests = [(s, 73, 1) for s in range(d.due-220)]
    tests += [(2*i, d.entry+2*i, 3) for i in range(m+1)]
    tests += [(2*i, d.mark-2*i, 2) for i in range(m+1)]
    tests += [(d.tick-2, d.port-2, 4), (d.tick, d.port, 3)]
    tests += [(s, 0, 1) for s in (d.due-11, d.due-10, d.due)]
    tests.sort()
    _, values = sample(x, tests, backend, flips=changes)
    raw = dict(zip(tests, values))
    rails = []
    for i in range(m+1):
        left = raw[2*i, d.entry+2*i, 3]
        right = raw[2*i, d.mark-2*i, 2]
        rails.append((left, right))
        if left != "10"+str(int(b)) or int(right[0]) != u or (v and right[1] != "1"):
            raise AssertionError(("lost a register", i, left, right, b, u))
        b ^= actions[i][0]
        u ^= actions[i][1]
    meeting = raw[d.tick-2, d.port-2, 4]
    if meeting[:3] != "10"+str(b ^ u) or (u and meeting[-1] != "1"):
        raise AssertionError(("missing generated bit", meeting, b, u))
    b ^= actions[-1][0]
    active = vote(b, u, v, w)
    delivery = raw[d.tick, d.port, 3]
    if int(delivery[0]) != 1-active or (u and not v and delivery[1] != "0"):
        raise AssertionError(("incorrect port", delivery))
    trace = "".join(raw[s, 73, 1] for s in range(d.due-220))
    first = detect(trace)
    trip = "".join(raw[s, 0, 1] for s in (d.due-11, d.due-10, d.due))
    if first != (d.due-252 if active else None):
        raise AssertionError(("incorrect first 00000", first))
    if active and trip != "111":
        raise AssertionError(("missing downstream trip", trip))
    if not active and any(c != PLATE[s % 137] for s, c in enumerate(trace)):
        raise AssertionError("quiet branch disturbed the receiver")
    return Report(d, first, tuple(rails), meeting, delivery, tuple(changes), trip)


def main():
    for changes in [(), ((4, 0),), ((4, 0), (17, 1)), ((21, 0),)]:
        r = replay(20, 0, 0, 1, 0, edits=changes)
        print("edits", r.changes, "meeting", r.meeting, "port", r.delivery,
              "first", r.first, "trip", r.trip)
    print(r.layout)


if __name__ == "__main__":
    main()
