"""A stationary two-contact reader on the growing Chime tail."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.tempo.field_carry_coda.compass_bell_crest_tempo_field_carry_coda import (
    DRIVE, PERIOD, STATION, chime, compile_program, digits, load, recur, tape,
)
from research.tempo.field_carry_ping.compass_bell_crest_tempo_field_carry_ping import _dates
from research.hidden_tile.mast.hidden_tile_mast import CLOCK, FIXED
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.general.sparse_tag.sparse_tag import source

WINDOW = PERIOD+24
SPACER = f"{0x474837:025b}"[::-1]


def west(p):
    """729 cells ordered from site -1 to the west. The last 728 repeat."""
    a, b = CLOCK, 0
    for _ in range(729):
        yield str((a >> p) & 1)
        a, b = ((a >> 1) | ((a & 1) << 13)) ^ (a | b), a


LEFT = "".join(west(1))[1:]


def stock(cells):
    a = "".join(west(8))
    k = cells-len(SPACER)-1
    if k < 0:
        raise ValueError("terminal stock too short")
    return (a[0]+(a[1:]*(k//728+1))[:k])[::-1]+SPACER


def width(anchor):
    d = ((8-anchor) % 14)//2
    return 8724+52*anchor+(-1-52*anchor-312*d) % 728


@lru_cache(maxsize=3)
def install(controls, backend="auto", *, stop=None):
    """Optional truncation preserves the exact cone for all three stations."""
    n = len(controls)+1
    anchor = PERIOD*n+9184
    full = width(anchor)
    extent = full if stop is None else min(full, stop-1-STATION+10)
    menu = chime.menu(recur.literal(controls), n+1)
    data = load(int(menu[-1]), stock(extent-PERIOD*n-17881), backend)
    for b in reversed(menu[:-1]):
        data = load(int(b), compile_program([DRIVE], data, backend), backend)
    if len(data) != extent:
        raise AssertionError("incorrect patch length")
    return Row(data+"01", -extent, left=LEFT if extent == full else "0")


def word(s, p):
    """One stationary phase word, ordered from the oldest bit to the newest."""
    cycle = "".join(str((FIXED[s][(p-WINDOW+i) % 14] >> 2) & 1) for i in range(14))
    return (cycle*(WINDOW//14+1))[:WINDOW+1]


def scan(column):
    """Return exact starts and positive contacts from one column, with no phase input."""
    binary(column)
    shots, marks = [], []
    for s, phases in enumerate(((12, 3, 8), (12, 3, 8, 4))):
        for p in phases:
            pattern = word(s, p)
            j = column.find(pattern)
            while j >= 0:
                (marks if p == 4 else shots).append(j+WINDOW)
                j = column.find(pattern, j+1)
    return tuple(sorted(shots)), tuple(marks)


def hits(column, depth):
    """Four Ping samples with the two extra lag-fourteen checks."""
    bits = int(binary(column)[::-1] or "0", 2)
    candidate = 0
    for d in range(1, depth+1):
        candidate |= (bits << (d*PERIOD+793)) & (bits << ((d+1)*PERIOD))
    rise = ~bits & ~(bits << 793) & candidate
    rise &= ~(bits >> 77) & (bits >> 91)
    return tuple(_dates(rise))


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    last_break: int
    onsets: tuple
    reports: tuple
    marks: tuple
    pairs: tuple
    flips: tuple


def replay(word, cycles=4, *, edit=None, backend="auto", full=False):
    if cycles < 1:
        raise ValueError("expected a positive number of cycles")
    controls = tape(tuple(digits(word)))
    n = len(controls)+1
    anchor = PERIOD*n+9184
    u = anchor+55+WINDOW
    stop = u+14*cycles
    row = install(controls, backend, stop=None if full else stop)
    live = chime.source(controls, n+1+3*cycles)
    flips = []
    change = 0
    if edit is not None:
        k, e, f = edit
        if not 0 <= k < n or e not in (0, 1) or f not in (0, 1):
            raise ValueError("expected an earlier turn and two Boolean switches")
        t = PERIOD*k+8614
        if e:
            flips.append((t, -8577))
        if f:
            d = 1 if live[k][1] else 3
            flips.append((t+d, -8581+d))
        change = e ^ f
    windows = [(t, STATION, 1) for t in range(u)]
    windows.extend((t, STATION-10, 11) for t in range(u, stop))
    mode, samples = sample(row, windows, backend, flips=flips)
    column = "".join(bits[-1] for bits in samples)
    last = max(i for i, (a, b) in enumerate(zip(column, column[14:])) if a != b)
    if last != anchor+54:
        raise AssertionError(("wrong heartbeat transition", last, anchor+54))
    shots, marks = scan(column)
    events = hits(column, 1)
    reports = tuple(t+91 for t in hits(column, 4))+marks
    if not flips:
        high = {PERIOD*k+9228 for k, (_, a, b) in enumerate(live[:n]) if a and b}
        expected = tuple(t+91 for t in sorted(high))+marks
        if reports != expected:
            raise AssertionError(("wrong reports", reports, expected))
        expected = tuple(t for t in sorted(high) if t-PERIOD not in high)
        if events != expected or bool(events) != (source(word).mark is not None):
            raise AssertionError(("wrong onset", events, expected))
    pairs = []
    for t in shots:
        a = int(column[t])
        d = 1 if a else 3
        b = int(samples[t+d][0])
        flag = int(samples[t+d][8])
        pairs.append((t, a, d, b, flag))
    expected = []
    for j, (_, a, b) in enumerate(live[n+1:]):
        a ^= change
        expected.append((u+14*(j//3)+5*(j%3), a, 1 if a else 3, b, a & b))
    if pairs != expected or marks != tuple(t+d for t, _, d, _, flag in pairs if flag):
        raise AssertionError(("wrong generated pairs or marks", pairs, expected, marks))
    return Result(mode, len(row.data), last, events, reports, marks, tuple(pairs), tuple(flips))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word")
    cli.add_argument("--cycles", type=int, default=4)
    cli.add_argument("--edit", type=int, nargs=3, metavar=("TURN", "FIRST", "SECOND"))
    cli.add_argument("--full", action="store_true")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    print(replay(args.word, args.cycles, edit=tuple(args.edit) if args.edit else None,
                 full=args.full, backend=args.backend))
