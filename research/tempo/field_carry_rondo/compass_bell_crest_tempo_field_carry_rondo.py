"""Regenerate a delayed 0110, pop a stationary singleton and break site zero."""
from argparse import ArgumentParser
from typing import NamedTuple

from research.tempo.field_carry_carol import compass_bell_crest_tempo_field_carry_carol as carol
from research.watch_head_canal.chime import watch_head_canal_chime as chime
from research.compass_bell_seven_sound.overview.compass_bell_aperture_seven_sound import BREAK, NORMAL
from research.compass_bell_seven_sound.port.compass_bell_aperture_seven_sound_port import load, slab
from research.compass_bell_seven_sound.two.compass_bell_aperture_seven_sound_two import step
from research.general.orbits.orbits import first
from research.watch_head_canal.overview.watch_head_canal import PACKET, SAFE, verify_safe
from research.watch_head_canal.needle.watch_head_canal_needle import walk

PINS = (30, 6, 7, 8)
TERMINAL = 0x123
START = 0x23
TESTS = ((84, 8), (86, 8), (93, 5), (95, 5))


class Record(NamedTuple):
    distance: int
    stations: int
    marker: int
    singleton: int | None
    empty: int | None
    first_loss: int | None
    locked: int | None


def pins(y):
    """Take a field starting at site one and read the four physical cells."""
    return "".join(str(y >> (j-1) & 1) for j in PINS)


def raw():
    """Clock calibration of the two-tick terminal job."""
    if walk(TERMINAL, 2) >> 6 != TERMINAL >> 6:
        raise AssertionError("wrong terminal header")
    if tuple(carol.tap(TERMINAL, j)+1 for j in (1, 2)) != (5, 3):
        raise AssertionError("expected both reads at absolute site five")
    if TERMINAL >> 6 != 4 or TERMINAL & 127 != START:
        raise AssertionError("expected raw 0010 and singleton signature")
    if TERMINAL >> 4 & 1 or not walk(TERMINAL, 2) >> 2 & 1:
        raise AssertionError("expected the low, then the high tap")


def replay(periods=1, *, word=chime.FLAG, edit=None, suffix=0):
    """Ordinary packed orbit. Diagnostic assignment only at the last station."""
    if periods < 1 or suffix < 0 or word not in chime.WORDS:
        raise ValueError("expected positive separation, nonnegative suffix and four bits")
    if edit is not None and (edit not in TESTS or word != chime.FLAG):
        raise ValueError("choose one assignment or one pin intervention")
    raw()
    m = 13*periods
    distance = 533*periods
    due = 1169+129*m
    stamp = due-106
    horizon = due+40
    z = slab(periods) | (chime.POSITIVE << distance) | (suffix << (distance+1800))
    row, zero = load(z, horizon)
    observed = [None]*13
    marker = singleton = empty = None
    count = 0
    for t in range(horizon+1):
        y = row >> (zero+1)
        if t == 170:
            value = "".join(str(y >> (distance+x-1) & 1) for x in chime.SITES)
            if value != chime.FLAG:
                raise AssertionError(("missing generated word", value))
        if t >= 1168:
            index, r = divmod(t-1168, 129)
            if index < m:
                b = distance-41*(index+1)
                if r == 0 and (y >> (b+41)) & 65535 != PACKET:
                    raise AssertionError(("missing packet", index))
                if r == 24:
                    if pins(y >> b) != chime.FLAG:
                        raise AssertionError(("wrong recovered word", index))
                    count += 1
        if t == stamp:
            for site, old, new in zip(PINS, chime.FLAG, word, strict=True):
                if old != new:
                    row ^= 1 << (zero+site)
        if edit and t == stamp+edit[0]:
            row ^= 1 << (zero+edit[1])
        y = row >> (zero+1)
        if pins(y) == chime.FLAG and marker is None:
            marker = t
        if y & 127 == START and singleton is None:
            singleton = t
            if (y & 1023) != TERMINAL:
                raise AssertionError(("wrong terminal table", t))
        if singleton is not None and t == singleton+2:
            if edit == (95, 5):
                if (y >> 4) & 1:
                    raise AssertionError("failed to flip the empty frontier")
            elif y >> 2 & 127 != walk(TERMINAL, 2) & 127:
                raise AssertionError(("missing empty parse", t))
            else:
                empty = t
        phase = t % 13
        face = row >> (zero-3) & 15
        if face != NORMAL[phase]:
            if (face != BREAK or observed[phase] == face >> 3 or count != m
                    or (marker, singleton, empty, t) != (stamp, stamp+93, stamp+95, due)
                    or edit is not None or word != chime.FLAG):
                raise AssertionError(("unexpected phase failure", t))
            return Record(distance, count, stamp, singleton, empty, t, None)
        observed[phase] = face >> 3
        if phase == 0 and y & 2047 in SAFE:
            if word == chime.FLAG and edit is None:
                raise AssertionError("unexpected lock on the intact orbit")
            if t < stamp or (edit is not None and t < stamp+edit[0]):
                raise AssertionError("premature lock")
            if (singleton is not None) != (edit == (95, 5)):
                raise AssertionError(("wrong active parse", word, edit, singleton))
            return Record(distance, count, stamp, singleton, empty, None, t)
        row = step(row)
    raise AssertionError("neither a first loss nor a permanent lock")


def verify_stream(word, *, backend="auto", through=None):
    """Scan for the first seven-bit activation on the full assembled Carol cone."""
    x = carol.install(word, backend)
    k = word.find("1")
    expected = None if k < 0 else carol.date(len(word)+2+k)-13
    if through is None:
        through = 5000 if expected is None else expected
    _, tick = first(x, f"{START:07b}"[::-1], through, backend, site=1)
    if tick != (expected if expected is not None and expected <= through else None):
        raise AssertionError(("wrong terminal job", expected, tick))
    return tick


def missed():
    """Raise the actual zero-job input in the unperturbed periodic neighborhood."""
    if carol.tap(carol.LOW, 1)+1 != 57:
        raise AssertionError("wrong missing writer tap")
    z, zero = load(slab(4) ^ (1 << 56), 573)
    for t in range(573):
        if not (z >> (zero+41) & 1) and z >> (zero+42) & 1:
            raise AssertionError(("leaking miss", t))
        z = step(z)
    lock = z >> (zero+42) & 2047
    if lock not in SAFE:
        raise AssertionError("missing earlier veto")
    return lock


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("periods", type=int, nargs="?", default=1)
    parser.add_argument("--controls", action="store_true")
    parser.add_argument("--stream", help="scan full Carol cone, potentially expensive")
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    print("Original", replay(args.periods))
    if args.controls:
        verify_safe()
        print("Earlier zero inversion, lock", hex(missed()))
        for w in chime.WORDS:
            print(w, replay(args.periods, word=w))
        for t, i in TESTS:
            print("Flip", t, i, replay(args.periods, edit=(t, i)))
    if args.stream is not None:
        print("First Carol singleton", verify_stream(args.stream, backend=args.backend))
