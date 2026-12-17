"""Unclocked phase-five detection at one site on repeated Apex turns."""

from argparse import ArgumentParser
from dataclasses import dataclass
from functools import lru_cache

from research.general.orbits.orbits import sample
from research.tag_relay_apex.beat.tag_relay_apex_beat import EVENT, MARK, SITE, START, baseline, starts
from research.tag_relay_apex.overview.tag_relay_apex_return import period, turn
from research.tag_relay_apex.selvedge.tag_relay_apex_selvedge import panel

SHORT = (88, 488, 889, 1290, 1687, 2086, 2487, 2888, 3285)
LONG = SHORT+(3644, 4041, 4442, 4843, 5241)


@lru_cache(maxsize=2)
def word(wide=True):
    end = (LONG if wide else SHORT)[-1]+1
    return MARK+"".join(str(baseline(START+j)) for j in range(len(MARK), end))


def detect(column, *, wide=True, dense=False):
    """Read only the column. No program, turn times, length or phase is needed."""
    probes = LONG if wide else SHORT
    if dense:
        target = word(wide)
        return tuple(t for t in starts(column) if column.startswith(target, t))
    return tuple(t for t in starts(column) if t+probes[-1] < len(column)
                 and all(column[t+j] == "1" for j in probes))


@dataclass(frozen=True)
class Report:
    backend: str
    phases: tuple
    clocks: tuple
    hits: tuple
    raw_hits: tuple
    column: str


def replay(i, ks=(), *, backend="auto"):
    """One exact light cone, through the final read and two stock periods."""
    ks = tuple(ks)
    if i not in range(16) or any(k not in range(101) for k in ks):
        raise ValueError("expected a phase 0..15 and integer spin counts 0..100")
    p = panel(ks, backend)
    row = p.board(i)
    end = p.end_time+202
    engine, data = sample(row, ((t, SITE, 1) for t in range(end)), backend)
    column = "".join(data)
    hits = detect(column)
    if hits != detect(column, dense=True):
        raise AssertionError("the sparse and full words disagree")
    times, phases = [0], [i]
    for k in ks:
        times.append(times[-1]+period(k))
        phases.append(turn(k, phases[-1]))
    wanted = tuple(t+START for t, s in zip(times, phases) if s == 5)
    if hits != wanted:
        raise AssertionError((hits, wanted))
    for t, s in zip(times, phases):
        if (column[t+EVENT] == "1") != (s == 5):
            raise AssertionError(("anomaly", t, s))
    # The shorter detector covers all starts inside the ordinary turns
    # if their spin counts are normalized, regardless of the final spin.
    if all(k <= 15 for k in ks):
        for dense in (False, True):
            short = detect(column, wide=False, dense=dense)
            if tuple(t for t in short if t < times[-1]) != tuple(t for t in hits if t < times[-1]):
                raise AssertionError("normalized detector")
    return Report(engine, tuple(phases), tuple(times), hits, starts(column), column)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("phase", type=int)
    parser.add_argument("spins", nargs="*", type=int)
    args = parser.parse_args()
    try:
        result = replay(args.phase, args.spins)
    except ValueError as exc:
        parser.error(str(exc))
    print("Visits", tuple(zip(result.clocks, result.phases)))
    print("Seven-tick candidates", len(result.raw_hits))
    print("Unclocked starts", result.hits)
    print("Column length", len(result.column))
    print(result.backend)


if __name__ == "__main__":
    main()
