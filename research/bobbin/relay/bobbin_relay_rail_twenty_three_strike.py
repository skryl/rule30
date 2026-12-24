"""One passive moving reader and the actual writes at period-23 array contacts.

The packed scalar evolution steers the head. A separate orbit_fast replay
checks every view and the next two steps on the addressed rays. No edit,
clock injection, arrival table or programmed meeting time is used.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.bobbin.relay.bobbin_relay_rail_twenty_three_reset import patch
from research.bobbin.relay.bobbin_relay_rail_twenty_three_watch import board, phases
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

REFERENCE = tuple(w >> 2 & 4095 for w in phases())
TAPS = (2, 3, 4, 5, 7, 9, 10, 11)


def key(view: int) -> int:
    return sum(((view >> j) & 1) << i for i, j in enumerate(TAPS))


LOOKUP = {key(v): i for i, v in enumerate(REFERENCE)}


def command(view: int) -> int:
    """Zero if both controls are low, two if the nearer one is high."""
    return min(view & 3, 2)


def label(view: int) -> int:
    return LOOKUP.get(key(view), 0)


def alarm(view: int) -> bool:
    return command(view) != command(REFERENCE[label(view)])


@dataclass(frozen=True)
class Hit:
    tick: int
    site: int
    view: int

    @property
    def digit(self) -> int:
        return (label(self.view) // 23) ^ (self.tick // 23 % 2)

    @property
    def changes(self) -> tuple[int, int]:
        """Differences of the next X and Y from their untriggered values."""
        u, v = command(self.view), command(REFERENCE[label(self.view)])
        return int(bool(u) != bool(v)), ((u == 2) ^ (v == 2)) & (1 ^ (self.view >> 2 & 1))


def trace(row: Row, through: int):
    """Produce each head view up to a finite replay horizon, starting at zero."""
    if through < 0:
        raise ValueError("negative tick")
    z, skip = -5, 0
    lo, hi = z-9-2*through, z+2+2*through
    w = int("".join(str(row[j]) for j in range(lo, hi+1)), 2)
    mask = (1 << (hi-lo+1))-1
    for t in range(through+1):
        view = (w >> (hi-z-2)) & 4095
        fire = not skip and alarm(view)
        yield t, z, view, fire
        if fire:
            skip = 186
        z += -1 if skip else 1
        skip = max(skip-1, 0)
        w = ((w >> 1) ^ (w | (w << 1))) & mask


def verify(hit: Hit, first: int, second: int):
    """Check outputs on old rays, including their downstream OR gate."""
    p = label(hit.view)
    normal = REFERENCE[(p+1) % 46]
    x, y = hit.changes
    if ((first ^ normal) >> 2 & 7) != (x + 2*y):
        raise AssertionError(f"primary writes at {hit.tick}")
    out = (first >> 4 & 1) ^ bool(first & 12)
    if (second >> 4 & 1) != out:
        raise AssertionError(f"downstream gate at {hit.tick}")


def replay(row: Row, through: int, backend="auto") -> tuple[str, list[Hit]]:
    """Cross-check the complete walk with one ordinary, unedited evolution."""
    steps = list(trace(row, through))
    visits = [Hit(t, z, v) for t, z, v, fire in steps if fire]
    requests = [(t, z-9, 12) for t, z, v, _ in steps]
    requests.extend((h.tick+r, h.site+r-9, 12) for h in visits for r in (1, 2))
    requests.sort()
    engine, raw = sample(row, requests, backend)
    views = {q: int(word, 2) for q, word in zip(requests, raw, strict=True)}
    for t, z, v, _ in steps:
        if views[t, z-9, 12] != v:
            raise AssertionError(f"head at tick {t}, site {z}")
    for h in visits:
        verify(h, *(views[h.tick+r, h.site+r-9, 12] for r in (1, 2)))
    return engine, visits


def first_writes(row: Row, count: int, through: int, backend="auto"):
    """Diagnostic scan for the first exceptional primary toggle on each tile."""
    if count < 1 or through < 0:
        raise ValueError("expected positive count and nonnegative time")
    requests = ((t, t-372*i-4, 2) for t in range(through+1) for i in range(count))
    engine, raw = sample(row, requests, backend)
    times = [None]*count
    for n, pair in enumerate(raw):
        t, i = divmod(n, count)
        if times[i] is None and (pair != "00") != bool(command(REFERENCE[t % 23])):
            times[i] = t
    return engine, times


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("data", nargs="?", default="01001101")
    parser.add_argument("--through", type=int, default=3200)
    parser.add_argument("--delay", type=int, default=0)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    row = patch(args.delay, args.data)
    engine, visits = replay(row, args.through, args.backend)
    _, idle = replay(board(args.data), args.through, args.backend)
    if idle:
        raise AssertionError("idle alarm")
    print(f"{engine}, through {args.through}, idle silent")
    if visits:
        _, turns = first_writes(row, len(visits), args.through, args.backend)
        print("tile tick site bit command change_XY first_X_command")
        for i, (hit, turn) in enumerate(zip(visits, turns)):
            x, y = hit.changes
            print(i, hit.tick, hit.site, hit.digit, command(hit.view), f"{x}{y}", turn)


if __name__ == "__main__":
    main()
