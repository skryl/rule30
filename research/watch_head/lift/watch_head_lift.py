"""Release an indefinitely propagating Rule 30 signal from one two-field command."""

from __future__ import annotations

import argparse
from dataclasses import dataclass

from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row
from research.watch_head.fuse.watch_head_fuse import WALL, tile

WORD = "1100110"
# Low bit at the left site. Advancing a band by one tick rotates its phase.
BELTS = (210782341, 737967846, 335757597, 990032338, 79908143,
         129153776, 72303884, 930657995, 679921980, 384122851,
         958324762, 131143701, 606983706, 523381141, 821016442)
LEFT = "".join(f"{BELTS[(1-i)%15]:030b}" for i in range(15))


def install(d: int, u: int, shift: int = 0) -> Row:
    """The rightmost 74 cells of a Fuse tile between two fixed periods."""
    return Row(tile(d, u)[166:], shift-57, LEFT, WALL)


def first_alarm(d: int, u: int, distance: int, backend: str = "auto",
                limit: int | None = None) -> tuple[str, int | None]:
    """Read just sites 0 through 13 at every tick on the displaced row."""
    if distance < 0:
        raise ValueError("expected a nonnegative distance")
    last = 95+29*(71+distance) if limit is None else limit
    x = install(d, u, 80+distance)
    engine, rows = sample(x, [(t, 0, 14) for t in range(last+1)], backend)
    when = next((t for t, s in enumerate(rows) if WORD in s), None)
    if when is not None and (not (d and u) or when <= distance):
        raise AssertionError(("spurious alarm", d, u, when))
    if limit is None and d and u and (when is None or when >= last):
        raise AssertionError(("undelivered", d, u, distance))
    return engine, when


def phase(n: int, t: int) -> int:
    """Phase at the output of the new band, with n beginning at 2."""
    return (1-n+t) % 15


def cut(n: int) -> int:
    return -57-30*(n+1)


def signature(pair: int) -> tuple[int, int]:
    """The first bit and the OR of the pair."""
    return pair & 1, int(bool(pair & 3))


def predict(count: int) -> list[int]:
    """Find proposed arrivals directly by running one packed cone.

    The proposals compress the independent replay. In particular, they
    are not supplied to Rule 30 as a schedule.
    """
    if count < 1:
        raise ValueError("expected at least one new record")
    lo = cut(count+1)
    last = 95+29*count
    x = int(cone(install(1, 1), lo, cut(2)+2*last+2)[::-1], 2)
    times = []
    n = 2
    for t in range(last+1):
        actual = signature((x >> (cut(n)-lo)) & 3)
        nominal = signature(BELTS[phase(n, t)])
        if actual != nominal:
            times.append(t)
            n += 1
            if len(times) == count:
                return times
        x ^= (x >> 1) | (x >> 2)
    raise AssertionError(("insufficient contacts", count, len(times)))


@dataclass(frozen=True)
class Event:
    band: int
    tick: int
    site: int
    rail: str
    old: str
    normal: str
    written: str
    offset: int


def replay(count: int, backend: str = "auto") -> tuple[str, list[Event]]:
    """Verify each contact and both written cells on one unedited orbit."""
    times = predict(count)
    windows = [(2, -13, 1), (12, -13, 7)]
    previous = -1
    for n, t in enumerate(times, 2):
        windows.extend((k, cut(n)+k-2, 4) for k in range(previous+1, t+1))
        windows.append((t+1, cut(n)+t-1, 2))
        previous = t
    order = sorted(range(len(windows)), key=lambda i: windows[i][0])
    engine, values = sample(install(1, 1), [windows[i] for i in order], backend)
    data = [""] * len(windows)
    for k, v in zip(order, values, strict=True):
        data[k] = v
    if data[:2] != ["1", WORD]:
        raise AssertionError(("wrong trigger", data[:2]))
    rows = iter(data[2:])
    events = []
    previous = -1
    for n, t in enumerate(times, 2):
        if not 15 <= t-(95 if n == 2 else previous) <= 29:
            raise AssertionError(("bad transit", n, previous, t))
        for k in range(previous+1, t+1):
            pair = next(rows)
            a, y = signature(int(pair[2:][::-1], 2))
            p = phase(n, k)
            x, z = signature(BELTS[p])
            old = f"{BELTS[(p-1)%15] >> 28:02b}"[::-1]
            if pair[:2] != old or ((a, y) != (x, z)) != (k == t):
                raise AssertionError(("incorrect arrival", n, k, pair))
        offset = -2 if a != x else -1
        normal = f"{BELTS[p] >> 28:02b}"[::-1]
        written = next(rows)
        changed = [j-2 for j in range(2) if written[j] != normal[j]]
        if changed != [offset] or old[1] != "0" or (a != x) == (y != z):
            raise AssertionError(("wrong write", n, t, old, normal, written))
        events.append(Event(n, t, cut(n)+t, pair[2:], old, normal, written, offset))
        previous = t
    return engine, events


def diagnostic(e: Event, backend: str = "auto") -> tuple[int, tuple[int, ...]] | None:
    """Separate copy. Undo just the selected write and time the next arrival."""
    n = e.band+1
    windows = [(t, cut(n)+t, 2) for t in range(e.tick+1, e.tick+97)]
    _, rows = sample(install(1, 1), windows, backend,
                     flip=(e.tick+1, e.site+1+e.offset))
    for t, pair in enumerate(rows, e.tick+1):
        a, y = signature(int(pair[::-1], 2))
        x, z = signature(BELTS[phase(n, t)])
        if (a, y) != (x, z):
            return t, tuple(j for j, changed in ((-2, a != x), (-1, y != z)) if changed)
    return None


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--records", type=int, default=12)
    parser.add_argument("--distance", type=int, default=96)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    name, visits = replay(args.records, args.backend)
    print(name, "band  tick  site  rail  old  normal  written  offset")
    for e in visits:
        print(f"{e.band:12} {e.tick:5} {e.site:5}    {e.rail}   {e.old}      {e.normal}"
              f"       {e.written}      {e.offset}")
    if args.diagnostic:
        for e, following in zip(visits, visits[1:]):
            alt = diagnostic(e, args.backend)
            if alt is not None and alt[0] < following.tick:
                t, offsets = alt
                offset = ",".join(map(str, offsets))
                print(f"Diagnostic copy after tick {e.tick} changes the next contact"
                      f" from ({following.tick}, {following.offset}) to ({t}, {offset})")
    _, hit = first_alarm(1, 1, args.distance, args.backend)
    print(f"With a displacement of {80+args.distance}, sites 0 through 13"
          f" first report {WORD} at tick {hit}")
