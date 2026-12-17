"""An undriven Queue write sends a packet through any number of stations.

Read absolute sites 0 and 1 on every tick. Comparing the sixteen
following sites checks packet regeneration and is optional for detection.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.compass_queue.overview.compass_queue import evolve, header, launch
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, Program
from research.watch_head.sentry.watch_head_sentry import tick

CLOCK = 0x13D6
SPACER = 0x2F7200151329C
PACKET = 0xADB
PROGRAM = Program(("1", "0"))
HEAD = int(("1"+header(PROGRAM)+"1")[::-1], 2)
WRITE = 196
OPEN = 0x2A954
CLOSED = 0x2A95C
SAFE = frozenset((
    36, 60, 92, 164, 220, 316, 348, 420, 448, 476, 572, 604, 612, 676, 704, 732,
    828, 860, 988, 1084, 1116, 1124, 1188, 1244, 1260, 1340, 1372, 1472, 1500,
    1532, 1596, 1628, 1636, 1700, 1728, 1756, 1852, 1884, 1956, 2012,
))


def medium():
    a, b = CLOCK, 0x1290
    out = []
    for _ in range(533):
        out.append(a)
        a, b = ((a >> 1) | ((a & 1) << 12)) ^ (a | b), a
    if (a, b) != (CLOCK, 0x1290):
        raise AssertionError("period")
    for j, x in enumerate(out):
        if out[(j+41) % 533] != (x >> 1) | ((x & 1) << 12):
            raise AssertionError("station phase")
    return tuple(out)


COLUMNS = medium()
WALL = "".join(str(c & 1) for c in COLUMNS)


def verify_safe():
    possible = SAFE
    for t in range(13):
        c = CLOCK >> t & 1
        if not c and any(x & 1 for x in possible):
            raise AssertionError("spurious hit")
        possible = {tick(x | b << 11, c) % 2048 for x in possible for b in (0, 1)}
    if not possible <= SAFE:
        raise AssertionError("closure")


def crossing():
    """Produce the 130 prefix entries of WatchHeadCanalTable.lean."""
    lower = sum((COLUMNS[40-i] >> 11 & 1) << i for i in range(41))
    width, possible = 57, {lower | PACKET << 41}
    for t in range(130):
        low = min(possible) % (1 << (width-6))
        endings = tuple(x >> (width-6) for x in sorted(possible))
        if any(x % (1 << (width-6)) != low for x in possible):
            raise AssertionError("common prefix")
        yield width-6, low, endings
        if t == 129:
            break
        c = CLOCK >> ((t+12) % 13) & 1
        if not c and any(x & 1 for x in possible):
            raise AssertionError("premature arrival")
        possible = {tick(x | b << width, c) % (1 << width)
                    for x in possible for b in (0, 1)}
        sample_word = min(possible)
        changes = 0
        for x in possible:
            changes |= sample_word ^ x
        if changes:
            same = (changes & -changes).bit_length()-1
            width = min(width, same+6)
            possible = {x % (1 << width) for x in possible}
    if width < 16 or any(x % 65536 != PACKET for x in possible):
        raise AssertionError("regeneration")


def lay(n, z):
    if n < 0 or z < 0:
        raise ValueError("negative station or word")
    return Row(f"{z:b}"[::-1], 41*n+1, WALL)


def install(n, word):
    if word not in ("", "0", "1"):
        raise ValueError("expected blank or a single letter")
    roof = evolve(HEAD << 10, 1+4*launch(0, word))
    return lay(n, SPACER | roof << 51)


@dataclass(frozen=True)
class Record:
    word: str
    distance: int
    sender: tuple[int, int] | None
    edited: bool
    locked: int | None
    arrivals: tuple[int, ...]
    first: int | None


def replay(n, word, edited=False, backend="auto"):
    if edited and word != "1":
        raise ValueError("no generated one")
    x = install(n, word)
    b = 41*n
    sender = (WRITE, b+248) if word == "1" else None
    # Only the detector pair is monitored on every tick. Intermediates
    # are checked on their predicted arrival ticks.
    end = 1142+129*n if word == "1" and not edited else 1300+129*n
    windows = {(t, 0, 2) for t in range(end+1)}
    windows.update((t, b, 12) for t in range(1145))
    arrivals = ()
    if sender:
        windows.add((WRITE, b+248, 16))
        if not edited:
            arrivals = tuple(1142+129*i for i in range(n+1))
            windows.update((t, b-41*i, 17) for i, t in enumerate(arrivals))
    windows = sorted(windows)
    name, rows = sample(x, windows, backend, flip=sender if edited else None)
    values = dict(zip(windows, rows, strict=True))
    first = next((t for t in range(end+1) if values[t, 0, 2] == "01"), None)
    if sender:
        roof = int(x.data[51:][::-1], 2)
        mark = evolve(HEAD << 10, 1+4*launch(3, "1"))
        if (evolve(roof, 64) != roof ^ 1 or evolve(roof, WRITE) != mark or
                values[WRITE, b+248, 16] != f"{mark:016b}"[::-1] or mark & 1):
            raise AssertionError("unconfirmed written symbol")
    for i, t in enumerate(arrivals):
        if int(values[t, b-41*i, 17][::-1], 2) != PACKET << 1:
            raise AssertionError(("packet", i))
    locked = None
    for t in range(1145):
        v = values[t, b, 12]
        if int(v[0]) != CLOCK >> (t % 13) & 1:
            raise AssertionError("unexpected local phase")
        if v[:2] == "01":
            if not arrivals or t != arrivals[0]:
                raise AssertionError("unexpected local contact")
            break
        if t % 13 == 0 and int(v[1:][::-1], 2) in SAFE:
            locked = t
            break
    if first != (arrivals[-1] if arrivals else None) or (locked is None) != bool(arrivals):
        raise AssertionError("missing first hit or silence certificate")
    return name, Record(word, b, sender, edited, locked, arrivals, first)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("separation", type=int, nargs="?", default=3)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostic", action="store_true")
    args = parser.parse_args()
    verify_safe()
    assert len(list(crossing())) == 130
    for w in ("", "0", "1"):
        print(*replay(args.separation, w, backend=args.backend))
    if args.diagnostic:
        print(*replay(args.separation, "1", True, args.backend))
