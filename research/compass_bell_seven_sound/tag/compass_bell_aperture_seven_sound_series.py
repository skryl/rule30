"""One literal 1110 tick per tag command. Detect the first 0010."""

from argparse import ArgumentParser
from typing import NamedTuple

from research.compass_bell.crest_grid_series import compass_bell_crest_grid_series as series
from research.compass_bell_seven_sound.overview.compass_bell_aperture_seven_sound import NORMAL
from research.general.orbits.orbits import sample
from research.watch_head_canal.layers.watch_head_canal_layers import check

PHASES = tuple(f"{v:04b}"[::-1] for v in NORMAL)


class Reading(NamedTuple):
    engine: str
    pulses: int
    visits: int
    appends: int
    mark: int | None
    fault: int | None
    through: int


def replay(h, n, mask, *, edit=None, extra=40, backend="auto"):
    """Read sites -3 through 4 and independently step the literal tag tape."""
    if extra < 0 or (edit is not None and edit < 0):
        raise ValueError("negative edit or extension")
    tape = series.seed(h, n, mask)
    row = series.encode(tape)
    count = series.command(h, 2**h-1)+extra+1
    if edit is not None and edit >= count:
        raise ValueError("edit beyond scan")
    changes = [] if edit is None else [(13*edit, 4)]
    engine, scans = sample(row, ((i, -3, 8) for i in range(13*count)), backend, flips=changes)
    pulses = visits = appends = 0
    fault = None
    for i, scan in enumerate(scans):
        face = scan[:4]
        varied = i >= 13 and scan[3] != scans[i-13][3]
        if (face == "0010") != varied:
            raise AssertionError(("period comparison", i, scan))
        if varied:
            fault = i
            break
        if face != PHASES[i % 13]:
            raise AssertionError(("oscillator", i, scan))
        pulses += int(face == "1110")

    expected = mark = None
    for j, (head, _) in enumerate(series.pace.heads(tape, count)):
        read = j % 36 == series.pace.MARK
        trigger = read and head == "1"
        offset = 13*j
        if (scans[offset][7] == "0") != trigger:
            raise AssertionError(("pin", j, scans[offset]))
        visits += int(read)
        if read and j != edit and scans[offset+10][5] != head:
            raise AssertionError(("moving head", j, scans[offset+10]))
        if trigger:
            mark = j
        if trigger or j == edit:
            if trigger != (j == edit):
                expected = offset+12
            break
        appends += int(head == "1" and bool(series.pace.TABLE.rules[j % 36]))
    if edit is not None and mark is not None and mark < edit:
        raise ValueError("edit after first mark")
    if fault != expected:
        raise AssertionError((fault, expected))
    return Reading(engine, pulses, visits, appends, mark, fault,
                   len(scans)-1 if fault is None else fault)


def layers(depth, bits, station=0):
    """Check the literal Layers run and the oscillator timing algebraically."""
    slot, writes, hit = check(depth, bits, 13*station)
    last = 13*(10*slot.time+53+129*station)
    if hit is not None and last+11 != hit:
        raise AssertionError("arrival offset")
    return slot.count, writes, slot.time, None if hit is None else last+12


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("h", type=int)
    parser.add_argument("n", type=int)
    parser.add_argument("mask")
    parser.add_argument("--edit", type=int, help="flip the active-low pin on this command")
    parser.add_argument("--backend", default="auto")
    print(replay(**vars(parser.parse_args())))
