"""Same-time physical inspection with an unchanged 533-site western medium.

The branch length of the third command is decided by the tap at tick 54.
The only optional edit sets that tap, independently of the loaded input.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import evolve, launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program
from research.watch_head_canal.overview.watch_head_canal import CLOCK, PACKET, SAFE, lay, verify_safe
from research.watch_head.sentry.watch_head_sentry import tick

MAIN = Program(("", "", "1"))
COPY = Program(("1", ""))
PREFIX = 0x7E498F29C


def install(n, word):
    if word not in ("000", "001"):
        raise ValueError("expected 000 or 001")
    upper = evolve(3 << 24, 2*launch(0, word))
    return lay(n, PREFIX | upper << 37)


def request(z):
    return not z & 8 or (not z & 48 and bool(z & 192))


def paths():
    """All branches of the eight-site certificate with a fresh free neighbor."""
    for high in (False, True):
        possible = {z for z in range(3, 256, 8) if request(z) == high}
        elapsed = 7 if high else 13
        for j in range(elapsed+1):
            yield high, j, sorted(possible)
            c = CLOCK >> ((4+j) % 13) & 1
            if j == elapsed:
                if any(z % 8 != 3 for z in possible) or (high and c):
                    raise AssertionError("bad endpoint")
                break
            if not c and any(z & 1 for z in possible):
                raise AssertionError("early contact")
            possible = {tick(z | u << 8, c) % 256 for z in possible for u in (0, 1)}


@dataclass(frozen=True)
class Record:
    word: str
    pin: tuple[int, int, int]
    edited: bool
    samples: tuple[int, ...]
    locked: bool
    first: int | None


def replay(n, word, force=None, backend="auto"):
    row = install(n, word)
    if force not in (None, 0, 1):
        raise ValueError("expected binary pin")
    b, a = 41*n, int(word[-1])
    v = 1-a if force is None else force
    edited = v == a
    inspection = 54, b+92
    last = max(676, 505+129*n)
    windows = {(t, 0, 2) for t in range(last+1)}
    windows.add((*inspection, 1))
    windows.update((4+13*i, b+1, 8) for i in range(39))
    windows.update((t, b, 2) for t in range(677 if v else 505))
    if v:
        windows.add((676, b+1, 11))
    else:
        windows.update((505+129*i, b-41*i, 17) for i in range(n+1))
    windows = sorted(windows)
    name, data = sample(row, windows, backend, flip=inspection if edited else None)
    values = dict(zip(windows, data, strict=True))
    if int(values[54, b+92, 1]) != 1-a:
        raise AssertionError("wrong sender cell")
    if any(values[t, b, 2] == "01" for t in range(677 if v else 505)):
        raise AssertionError("early local hit")
    local = tuple(int(values[4+13*i, b+1, 8][::-1], 2) for i in range(39))
    for i, z in enumerate(local):
        if z % 8 != 3 or request(z) != (i == 38 and not v):
            raise AssertionError(("bad inspection", i, z))
    locked = bool(v and int(values[676, b+1, 11][::-1], 2) in SAFE)
    if v and not locked:
        raise AssertionError("missing lock")
    if not v:
        for i in range(n+1):
            if int(values[505+129*i, b-41*i, 17][::-1], 2) != PACKET << 1:
                raise AssertionError(("bad packet", i))
    first = next((t for t in range(last+1) if values[t, 0, 2] == "01"), None)
    if first != (None if v else 505+129*n):
        raise AssertionError("unexpected stationary contact")
    return name, Record(word, (*inspection, v), edited, local, locked, first)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("separation", type=int, nargs="?", default=13)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    verify_safe()
    assert len(list(paths())) == 22
    for w in ("000", "001"):
        print(*replay(args.separation, w, None, args.backend))
        if args.diagnostic:
            print(*replay(args.separation, w, int(w[-1]), args.backend))
