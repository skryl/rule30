"""Detect phase five on a sequence of arbitrary sixteen-state maps."""

from argparse import ArgumentParser, ArgumentTypeError
from dataclasses import dataclass
from functools import lru_cache

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_sixteen.hidden_tile_holly_sixteen import PHASES, WIDTHS
from research.general.orbits.orbits import sample
from research.tag_relay_apex.beat.tag_relay_apex_beat import MARK, SITE, START, baseline, starts
from research.tag_relay_apex.bridge.tag_relay_apex_bridge import FULL_COST, compile as bridge, geometry
from research.tag_relay_apex.selvedge_wide.tag_relay_apex_selvedge_wide import suffix, timing

COUNT = 372
LENGTH = 395*COUNT+29
EXTENSION = 24
DEMO = tuple((i*i+3*i+1) % 16 for i in range(16))


def probe(k):
    if k < 0:
        raise ValueError("negative block index")
    base = 395*k+417
    return next(j for j in range(base, base+7) if baseline(START+j))


PROBES = tuple(map(probe, range(COUNT)))


@lru_cache(maxsize=1)
def pattern():
    return MARK+"".join(str(baseline(START+j)) for j in range(len(MARK), LENGTH))


def detect(column, *, dense=False):
    """All complete matches, independent of the data, table sequence and clock."""
    if dense:
        target = pattern()
        return tuple(t for t in starts(column) if column.startswith(target, t))
    return tuple(t for t in starts(column)
                 if t+LENGTH <= len(column) and all(column[t+j] == "1" for j in PROBES))


@dataclass(frozen=True)
class Report:
    backend: str
    spins: int
    phases: tuple
    candidates: int
    hits: tuple
    column: str


def replay(i, tables=(DEMO,), *, backend="auto"):
    """Replay the certified suffix on a single exact cone."""
    if i not in range(16):
        raise ValueError("expected an initial phase in 0..15")
    tables = tuple(tuple(f) for f in tables)
    scripts = tuple(map(bridge, tables))
    for script in scripts:
        if geometry(script) != (43639, FULL_COST):
            raise AssertionError("wrong bridge geometry")
    spins, landing = timing(scripts, EXTENSION)
    end = landing+662+202
    row = suffix(scripts, i, EXTENSION, backend)
    points = [(t, SITE, 1) for t in range(end)]
    points.extend((FULL_COST*n, 0, 38) for n in range(len(tables)+1))
    points.sort()
    engine, values = sample(row, points, backend)
    column = "".join(s for (_, j, _), s in zip(points, values) if j == SITE)
    hits = detect(column)
    if hits != detect(column, dense=True):
        raise AssertionError("disagreement between dense and sparse detectors")

    labels = [i]
    for table in tables:
        labels.append(table[labels[-1]])
    packets = [s for (_, j, _), s in zip(points, values) if j == 0]
    for s, label in zip(packets, labels):
        if not s.startswith(word(PHASES[label], WIDTHS[label])):
            raise AssertionError(("physical phase", label, s))
    expected = tuple(n*FULL_COST+START for n, s in enumerate(labels) if s == 5)
    if hits != expected:
        raise AssertionError((hits, expected))
    return Report(engine, spins, tuple(labels), len(starts(column)), hits, column)


def table(text):
    if len(text) != 16 or set(text.lower()) - set("0123456789abcdef"):
        raise ArgumentTypeError("give sixteen hexadecimal phase images in order")
    return tuple(int(d, 16) for d in text)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("phase", type=int, choices=range(16))
    parser.add_argument("tables", nargs="*", type=table, help="one hex word per map")
    args = parser.parse_args()
    result = replay(args.phase, args.tables or (DEMO,))
    print("Phases", result.phases)
    print("Terminal spins", result.spins)
    print("Column length", len(result.column))
    print("Seven-tick candidates", result.candidates)
    print("Alarm starts", result.hits)
    print(result.backend)


if __name__ == "__main__":
    main()
