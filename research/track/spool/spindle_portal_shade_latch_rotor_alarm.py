"""A stationary report of a generated eight-state predicate.

The moving result drives a speed marker. The closing patch converts
that motion to eight consecutive samples 01101101 at site -6. A flip
at the earlier marker is a separate causal test. An absent match in
the replay is only an observation through its stated cutoff.
"""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit.grid_revisit_clock_rail_counter import cap
from research.general.orbits.orbits import EXE, first, sample
from research.general.rule30.rule30 import Row
from research.track.spool.spindle_portal_shade_latch_rotor import state
from research.track.spool.spindle_portal_shade_latch_rotor_control import compile_map
from research.track.spool.spindle_portal_shade_latch_rotor_drive import install as supply

WORD = "01101101"
SITE = -6


@dataclass(frozen=True)
class Alarm:
    row: Row
    frame: tuple
    decision: tuple
    until: int


def install(data, flag, code, mask):
    """The complement goes to the marker, so a true predicate selects a hit."""
    d = supply(data, flag, code, mask ^ 255)
    buffer = (d.tick+119)//120
    c = 33*buffer+44
    edge = len(d.row.data)+203*c+7847-d.tick
    end = d.tick+510*c+17588
    gap = (d.row.left[::-1]*(c+36))[1:]
    row = Row(cap(end)+gap+d.row.data, -1160-4*end, "01", "0")
    assert row.start+len(row.data) == edge+1
    t, x, w = d.header[-1]
    u, y = d.decision
    return Alarm(row, (t, x+edge, w), (u, y+edge), end+232)


def replay(a, *, flip=False, backend="auto"):
    if backend == "python" or (backend == "auto" and not EXE.is_file()):
        raise RuntimeError("build orbit_fast before replaying an alarm")
    edit = a.decision if flip else None
    _, (word, bit) = sample(a.row, [a.frame, (*a.decision, 1)], backend, flip=edit)
    engine, last = first(a.row, WORD, a.until, backend, site=SITE, vertical=True, flip=edit)
    return engine, state(word), int(bit), None if last is None else last-7


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("data")
    p.add_argument("flag", type=int, choices=(0, 1))
    p.add_argument("code")
    p.add_argument("mask", type=lambda s: int(s, 0))
    p.add_argument("--tables", action="store_true",
                   help="read code as a comma-separated list of eight-digit maps")
    p.add_argument("--flip", action="store_true")
    p.add_argument("--backend", default="auto")
    args = p.parse_args()
    code = "".join(map(compile_map, args.code.split(","))) if args.tables else args.code
    a = install(args.data, args.flag, code, args.mask)
    engine, label, bit, first_hit = replay(a, flip=args.flip, backend=args.backend)
    print(engine, "label", label, "speed bit at", a.decision, bit, "flip after sample", args.flip)
    print(WORD, "at", SITE, "first start", first_hit, "observed through", a.until)


if __name__ == "__main__":
    main()
