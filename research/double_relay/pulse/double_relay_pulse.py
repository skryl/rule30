"""Find consecutive signed openings in the actual Rule 30 rows by local events."""
import argparse
from typing import NamedTuple

from research.double_relay.frame.double_relay_frame import Frame, JUDGE, install
from research.double_relay.guard.double_relay_guard import _evolve, _number, _step
from research.general.orbits.orbits import cone


TAPS = (-14, -5, -4, -1)
MASK = sum(1 << (17+j) for j in TAPS)


def flash(raw, j):
    """The four sites at j+TAPS read 0010, in spatial order."""
    return _number(raw, j-17, 17) & MASK == 1 << 13


class Opening(NamedTuple):
    tick: int
    site: int
    gate: int
    finish: bool


def _events(row):
    """For valid signed tapes, emit every opening up to the key, inclusive."""
    if not row.data.endswith("1") or row.right != "0":
        raise ValueError("expected a finite patch ending at the rightmost one")
    s = row.start+len(row.data)-2
    t, extent, hi = 0, 128, s+2
    lo = hi-extent
    raw = int(cone(row, lo, hi)[::-1], 2)
    while True:
        j = s-lo-t
        if j < 62:
            extent *= 2
            lo = hi-extent
            raw = _evolve(int(cone(row, lo, hi)[::-1], 2), t)
            j = s-lo-t
        if flash(raw, j):
            event = Opening(t, s, _number(raw, j), not _number(raw, j-16))
            yield event, raw, j
            if event.finish:
                return
            s -= 9
            # Test the new destination on this row as well.
            continue
        t += 1
        raw = _step(raw)


def openings(row):
    return (e for e, _, _ in _events(row))


def observe(row):
    """Read Fold from events alone. Stop on the first judgment header."""
    for i, (e, raw, j) in enumerate(_events(row)):
        if i % 11 == 0 and not e.finish:
            code = 4*_number(raw, j-18)+2*_number(raw, j-40)+_number(raw, j-62)
            yield Frame(e.tick, e.site, code, e.gate)
            if code == JUDGE:
                return
    raise ValueError("missing Fold judgment")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("y", type=int)
    row = install(p.parse_args().y).row
    for frame in observe(row):
        print(frame)
    for e in openings(row):
        if e.finish:
            print(e)


if __name__ == "__main__":
    main()
