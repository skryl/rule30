"""Compare fixed temporal and spatial receivers of the second Spruce launch."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.spruce.hidden_tile_spruce import CONTACTS, load
from research.hidden_tile.spruce_alarm.hidden_tile_spruce_alarm import COVER, MARKER, SITE
from research.general.orbits.orbits import sample

TAP = -1056
HORIZONTAL = "1001111101011"
VERTICAL = "1110101000001001"
START = TAP + 1 - len(HORIZONTAL)


@dataclass(frozen=True)
class Scope:
    backend: str
    band: tuple[int, ...]
    across: tuple[int, ...]
    vertical: tuple[int, ...]
    suffix: tuple[int, ...]
    trace: str


def matches(trace, word):
    return tuple(t for t in range(len(trace)) if trace.endswith(word, 0, t+1))


def observe(b=1, veto=None, backend="auto"):
    if veto is not None and (not b or veto not in range(4)):
        raise ValueError("expected an occupied contact numbered 0 through 3")
    flips = () if veto is None else (CONTACTS[veto],)
    width = SITE + len(MARKER) - START
    windows = [(t, START, width) for t in range(COVER)]
    name, rows = sample(load(b), windows, backend, flips=flips)
    # sample records the row before a flip. Include the edit at its own tick.
    for t, j in flips:
        if START <= j < START + width:
            k = j - START
            row = rows[t]
            rows[t] = row[:k]+str(1-int(row[k]))+row[k+1:]
    band = tuple(t for t, row in enumerate(rows) if row.endswith(MARKER))
    across = tuple(t for t, row in enumerate(rows) if row.startswith(HORIZONTAL))
    trace = "".join(row[TAP-START] for row in rows)
    vertical = matches(trace, VERTICAL)
    suffix = matches(trace, VERTICAL[1:])
    return Scope(name, band, across, vertical, suffix, trace)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("b", type=int, nargs="?", default=1, choices=range(2))
    p.add_argument("--backend", default="auto")
    p.add_argument("--veto", type=int, choices=range(4))
    result = observe(**vars(p.parse_args()))
    print(result.backend, "19 sites", result.band, "13 sites", result.across,
          "16 ticks", result.vertical, "15 ticks", result.suffix)
    for tick in result.suffix:
        print(tick, result.trace[tick+1-len(VERTICAL):tick+1])
