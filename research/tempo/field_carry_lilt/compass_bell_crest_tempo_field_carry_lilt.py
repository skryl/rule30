"""Search every tick of a local eleven-bit clock and replay either raw contact edit."""
from argparse import ArgumentParser
from dataclasses import dataclass, field

from research.tempo.field_carry_choral.compass_bell_crest_tempo_field_carry_choral import PERIOD, PROBE, chime, peal, recur, supply
from research.hidden_tile.oak.hidden_tile_oak import STATION, found
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row

KEY = "10100111101"
LAG = 3*PERIOD


def beats(column):
    """All occurrences, including overlapping windows. Dates are the final ticks."""
    i = column.find(KEY)
    while i >= 0:
        yield i+len(KEY)-1
        i = column.find(KEY, i+1)


def first_change(history):
    present = set(history)
    omitted = (t+LAG for t in history if t+LAG not in present)
    new = (t for t in history if t >= LAG+len(KEY)-1 and t-LAG not in present)
    return min(min(omitted, default=float("inf")), min(new, default=float("inf")))


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    changes: tuple
    source_step: int | None
    raw_loss: int | None
    masked_loss: int | None
    reports: tuple
    selectors: str
    history: tuple = field(repr=False)


def replay(word, *, extra=0, edit=None, backend="auto"):
    if extra < 0:
        raise ValueError("extra turns must be nonnegative")
    controls = peal.deck(word)
    turns = len(controls)+1+extra
    data = supply(chime.menu(recur.literal(controls), turns), backend)
    row = Row(data+"01", -len(data))
    pairs = chime.source(controls, turns)
    source_step = next((i+1 for i, a, b in pairs if a and b), None)
    flips = []
    if edit is not None:
        k, e, f = edit
        if not 0 <= k < turns:
            raise ValueError("edit outside the replay")
        t = PERIOD*k+8614
        if e:
            flips.append((t, -8577))
        if f:
            d = 1 if pairs[k][1] else 3
            flips.append((t+d, -8581+d))
    windows = []
    for i in range(turns):
        t = PERIOD*i+8614
        windows.extend([(t-8614, 0, 1), (t, -8577, 1), (t+1, -8580, 1), (t+3, -8578, 1)])
    mode, taps = sample(row, windows, backend, flips=flips)
    s = 0
    emitted, selectors = [], ""
    for i, (_, a, b) in enumerate(pairs):
        pin, first, high, low = taps[4*i:4*i+4]
        if ((not flips and a != s) or int(pin) != s or int(first) != 1-s
                or int(high if s else low) != b):
            raise AssertionError(("bad raw contacts", i, s, b))
        selectors += pin
        e, f = edit[1:] if edit and edit[0] == i else (0, 0)
        s = 1 ^ s ^ b ^ e ^ f
        emitted.append(s)
    end = PERIOD*(turns-1)+41000
    _, bits = sample(row, ((t, j, 1) for t in range(end) for j in (PROBE, STATION)),
                     mode, flips=flips)
    column = "".join(bits[1::2])
    history = tuple(beats(column))
    change = first_change(history)
    if change >= end:
        change = None
    hits = tuple(found(column))
    if hits != tuple(PERIOD*i+9229 for i, b in enumerate(emitted) if b):
        raise AssertionError("Oak word disagrees with returning result")
    reports = tuple(t+31290 for t in hits if t-PERIOD in hits)
    if not flips and change != (reports[0]-31291 if reports else None):
        raise AssertionError(("wrong masked break", change, reports))
    return Result(mode, len(row.data), tuple(flips), source_step, peal.loss(bits[::2]), change,
                  reports, selectors, history)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--edit", type=int, nargs=3, metavar=("TURN", "FIRST", "SECOND"))
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.word, extra=args.extra, edit=args.edit, backend=args.backend))
