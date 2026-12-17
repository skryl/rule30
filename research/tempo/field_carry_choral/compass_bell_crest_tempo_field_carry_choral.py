"""A missing beat 101 ticks after the first high reply on a recurring Rule 30 reader."""
from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.tempo.field_carry import compass_bell_crest_tempo_field_carry as carry
from research.tempo.field_carry_chime import compass_bell_crest_tempo_field_carry_chime as chime
from research.tempo.field_carry_peal import compass_bell_crest_tempo_field_carry_peal as peal
from research.tempo.field_carry_recur import compass_bell_crest_tempo_field_carry_recur as recur
from research.hidden_tile.ash.hidden_tile_ash import _put
from research.hidden_tile.oak.hidden_tile_oak import DRIVE, STATION, found
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.two.five_rearm.two_five_rearm import compile_program

PERIOD = recur.PERIOD
PROBE = -7834
TONE = carry.packet(7514, sum(((0x1654f >> (i % 17)) & 1) << i for i in range(7514)))


def load(b, text, backend):
    """A 442-cycle tone ahead of the primer, two heads and outbound guard."""
    text = _put(_put(text, 0, backend), 1, backend)
    text = recur.extend(text[:-1], 568, carry.field(), backend)+f"{carry.MASKS[9][b]:011b}"[::-1]
    text = recur.extend(text, 1100, carry.inlet(b), backend)
    return recur.extend(text, 7514, TONE, backend)


@lru_cache(maxsize=8)
def supply(controls, backend):
    """Install a finite cone from literal operands, with no head predictions."""
    if not controls:
        return ""
    tail = compile_program([DRIVE], supply(controls[1:], backend), backend)
    data = load(int(controls[0]), tail, backend)
    if len(data) != PERIOD*len(controls):
        raise AssertionError("wrong installed width")
    return data


@dataclass(frozen=True)
class Result:
    backend: str
    cells: int
    source_step: int | None
    first_loss: int | None
    marks: tuple
    reports: tuple
    selectors: str
    changes: tuple


def replay(word, *, extra=0, edit=None, backend="auto"):
    """The optional diagnostic edit=(turn, flip first, flip second) is applied after reading."""
    if extra < 0:
        raise ValueError("extra turns must be nonnegative")
    controls = peal.deck(word)
    turns = len(controls)+1+extra
    data = supply(chime.menu(recur.literal(controls), turns), backend)
    row = Row(data+"01", -len(data))
    pairs = chime.source(controls, turns)
    first = next((i+1 for i, a, b in pairs if a and b), None)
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
        t = PERIOD*i
        windows += [(t, 0, 2), (t+7514, -7514, 1), (t+8614, -8614, 45),
                    (t+8615, -8614, 45), (t+8617, -8614, 45), (t+9182, -8695, 1),
                    (t+9184, -8697, 2)]
    mode, taps = sample(row, windows, backend, flips=flips)
    s, selectors, markers, emits = 0, "", [], []
    for i, (_, expected, b) in enumerate(pairs):
        pin, ready, x, early, late, val, guard = taps[7*i:7*i+7]
        a = 1-int(x[37])
        d, y = (1, early) if a else (3, late)
        if (pin != str(a)+"1" or ready != str(a) or a != s or
                x[24:41] != carry.expected(2*a+16*b)):
            raise AssertionError(("incorrect first job", i, x))
        e, f = edit[1:] if edit and i == edit[0] else (0, 0)
        if edit is None and a != expected:
            raise AssertionError(("head disagrees with tag tape", i, expected, a))
        if int(y[33+d]) != b:
            raise AssertionError(("wrong second raw tap", i))
        if not e:
            if (y[24+d:41+d] != carry.expected(3+16*b) or y[28:30] != str(a)+str(1-b)
                    or int(y[34]) != (a & b)):
                raise AssertionError(("wrong second command", i, y))
        selectors += str(a)
        if y[34] == "1":
            markers.append(PERIOD*i+8614+d)
        s = 1 ^ a ^ b ^ int(e) ^ int(f)
        if val != str(s) or guard != str(1-s)+"1":
            raise AssertionError(("incorrect transmission", i, val, guard))
        emits.append(s)
    end = PERIOD*(turns-1)+41000
    _, bits = sample(row, ((t, j, 1) for t in range(end) for j in (PROBE, STATION)),
                     mode, flips=flips)
    loss = peal.loss(bits[::2])
    hits = tuple(found("".join(bits[1::2])))
    if hits != tuple(PERIOD*i+9229 for i, s in enumerate(emits) if s):
        raise AssertionError(("wrong temporal word", hits))
    reports = tuple(t+31290 for t in hits if t-PERIOD in hits)
    if edit is None:
        if reports != tuple(t+31904 for t in markers):
            raise AssertionError(("incorrect tag report", reports, markers))
        if loss != (markers[0]+101 if markers else None):
            raise AssertionError(("wrong loss of period", loss, markers))
    return Result(mode, len(row.data), first, loss, tuple(markers), reports, selectors, tuple(flips))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("word")
    parser.add_argument("--extra", type=int, default=0)
    parser.add_argument("--edit", type=int, nargs=3, metavar=("TURN", "FIRST", "SECOND"))
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print(replay(args.word, extra=args.extra, edit=args.edit, backend=args.backend))
