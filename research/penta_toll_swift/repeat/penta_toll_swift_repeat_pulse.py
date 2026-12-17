"""Read a stationary timing signal without dates or labels.

A single unedited finite orbit gives the whole time column at -5590.
No queue, source state, start phase or known firing date enters listen.
Only the independent checks below it use the turn length and origin.
"""
from argparse import ArgumentParser
from typing import NamedTuple

from research.general.orbits.orbits import sample
from research.penta_toll.overview.penta_toll import ANCHOR, PERIOD, PROBES, SENSOR, scan
from research.penta_toll_swift.overview.penta_toll_swift import install

BASE = ANCHOR-70
TAPS = tuple(70+j for j in PROBES[8:])
LEVEL = 396
SPAN = max(TAPS)


class Timing(NamedTuple):
    pulses: tuple
    missing: tuple
    intervals: tuple


def indices(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low


def listen(column):
    """Check all complete 33-sample windows, then compare successive dates."""
    if set(column) - {"0", "1"}:
        raise ValueError("expected raw binary samples")
    if len(column) <= SPAN:
        return Timing((), (), ())
    data = int(column[::-1], 2)
    edges = ~data & ((1 << (len(column)-SPAN))-1)
    for t in TAPS:
        edges &= data >> t
    level = data >> LEVEL
    pulses = tuple(indices(edges & level))
    missing = tuple(indices(edges & ~level))
    intervals = tuple(a for a, b in zip(pulses, pulses[1:]) if b-a == 2*PERIOD)
    return Timing(pulses, missing, intervals)


PROGRAM = (("skip", False), ("triple", False)) + (("skip", False),)*8 + (("stop", False),)*3
ADMIT = tuple(j in (0, 9) for j in range(len(PROGRAM)))


def trial(tail, *, backend="auto", flip=False):
    """Use two open entrances. An optional change is a separate diagnostic run."""
    row = install(tail, PROGRAM, backend=backend, admissions=ADMIT)
    end = -row.start+SENSOR
    edit = (2*PERIOD-344, 220) if flip else None
    name, data = sample(row, [(t, SENSOR, 1) for t in range(end+1)], backend, flip=edit)
    column = "".join(data)
    timing = listen(column)
    if sorted(timing.pulses+timing.missing) != [BASE+PERIOD*k for k in range(2*len(PROGRAM))]:
        raise AssertionError("failed to recover the fixed clock")
    if scan(column) != tuple(t+70 for t in timing.missing):
        raise AssertionError("sparse words and missing beats disagree")
    if timing.intervals != tuple(t-PERIOD for t in timing.missing if t >= PERIOD):
        raise AssertionError("two-pulse timing disagreement")
    return name, timing


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--backend", default="auto")
    parser.add_argument("--diagnostics", action="store_true")
    args = parser.parse_args()
    for flip in range(1+int(args.diagnostics)):
        for bits in ("101001", "001001"):
            code, report = trial(bits, backend=args.backend, flip=bool(flip))
            print(code, bits, "flip" if flip else "raw", len(report.pulses), "pulses",
                  "absent", report.missing, "double gaps", report.intervals, flush=True)
