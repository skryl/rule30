"""Paired tag comparisons on a fixed period-101 exterior, followed by quiet stock."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.tempo.field_carry_choral.compass_bell_crest_tempo_field_carry_choral import PERIOD, STATION, chime, load, recur
from research.tempo.field_carry_duet.compass_bell_crest_tempo_field_carry_duet import digits, tape
from research.tempo.field_carry_ping.compass_bell_crest_tempo_field_carry_ping import _dates
from research.hidden_tile.oak.hidden_tile_oak import DRIVE, LEFT, _stock, _wave
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.general.sparse_tag.sparse_tag import source
from research.two.five_rearm.two_five_rearm import compile_program


def width(n):
    anchor = PERIOD*n+9184
    quota = 8800+7*anchor
    return quota+(100-10*anchor-quota) % 101


@lru_cache(maxsize=3)
def install(controls, turns, backend="auto", *, stop=None):
    """stop optionally retains exactly enough initial data for the requested column."""
    n = turns-1
    if n < len(controls):
        raise ValueError("the terminal turn must follow the full comparison input")
    extent = width(n) if stop is None else min(width(n), stop-1-STATION)
    terminal = extent-PERIOD*n-17881
    if terminal < 82:
        raise ValueError("too few terminal cells")
    menu = chime.menu(recur.literal(controls), turns)
    data = load(int(menu[-1]), _stock(terminal), backend)
    for b in reversed(menu[:-1]):
        data = load(int(b), compile_program([DRIVE], data, backend), backend)
    if len(data) != extent:
        raise AssertionError("incorrect patch length")
    return Row(data+"01", -extent, left=LEFT if extent == width(n) else "0")


def scan(column):
    """Check all ticks with no launch phase, turn count or tag data supplied."""
    bits = int(binary(column)[::-1] or "0", 2)
    old = bits << 793
    active = (old ^ (bits << 1096)) & ((1 << len(column))-1)
    rise = active & ~(bits | old) & (bits << (2*PERIOD)) & (old << PERIOD)
    alarm = active & (bits ^ (bits << (2*PERIOD)))
    alarm &= (old << (4*PERIOD)) & (old << (3*PERIOD)) & ~(old << (2*PERIOD))
    return tuple(_dates(rise)), tuple(_dates(alarm))


@dataclass(frozen=True)
class Result:
    backend: str
    full_cells: int
    tested_cells: int
    ticks: int
    sparse_mark: int | None
    chime_mark: int | None
    onsets: tuple
    alarms: tuple
    flips: tuple


def replay(word, *, extra=0, edit=None, backend="auto", tail=PERIOD, full=False):
    if min(extra, tail) < 0:
        raise ValueError("negative turn or tick count")
    pairs = tuple(digits(word))
    controls = tape(pairs)
    n = len(controls)+extra
    turns = n+1
    anchor = PERIOD*n+9184
    stop = anchor+121715+tail
    row = install(controls, turns, backend, stop=None if full else stop)
    live = chime.source(controls, turns)
    mark = source(word).mark
    steps = tuple(i+1 for i, a, b in live if a and b)
    expected = {PERIOD*(6*i+5)+9228 for i, (x, y) in enumerate(pairs) if x != y}
    flips = []
    if edit is not None:
        i, e, f = edit
        if not 0 <= i < len(pairs) or e not in (0, 1) or f not in (0, 1):
            raise ValueError("expected an existing digit and two Boolean switches")
        k = 6*i+5
        t = PERIOD*k+8614
        if e:
            flips.append((t, -8577))
        if f:
            delay = 1 if live[k][1] else 3
            flips.append((t+delay, -8581+delay))
        if e != f:
            expected ^= {PERIOD*k+9228}
    mode, samples = sample(row, ((t, STATION, 1) for t in range(stop)), backend, flips=flips)
    column = "".join(samples)
    onsets, alarms = scan(column)
    if alarms != tuple(sorted(expected)):
        raise AssertionError(("incorrect comparison", alarms, expected))
    if not flips:
        high = {PERIOD*k+9228 for k, (_, a, b) in enumerate(live) if a and b}
        starts = tuple(t for t in sorted(high) if t-PERIOD not in high)
        if onsets != starts or bool(starts) != (mark is not None):
            raise AssertionError(("incorrect joint onset", onsets, starts))
    phase = 0
    for j, (_, _, b) in enumerate(live):
        phase ^= 1 ^ b
        if edit is not None and j == k:
            phase ^= e ^ f
    if column[anchor:] != _wave(phase, stop-anchor):
        raise AssertionError("wrong terminal marker or stock continuation")
    return Result(mode, width(n)+2, len(row.data), stop, mark, steps[0] if steps else None,
                  onsets, alarms, tuple(flips))


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word")
    cli.add_argument("--extra", type=int, default=0)
    cli.add_argument("--tail", type=int, default=PERIOD)
    cli.add_argument("--edit", type=int, nargs=3, metavar=("DIGIT", "FIRST", "SECOND"))
    cli.add_argument("--full", action="store_true")
    cli.add_argument("--backend", default="auto")
    args = cli.parse_args()
    print(replay(args.word, extra=args.extra, tail=args.tail, edit=args.edit,
                 full=args.full, backend=args.backend))
