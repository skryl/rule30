"""The second raw generated band is a stationary all-tick detector."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.hidden_tile.spruce.hidden_tile_spruce import CONTACTS, band, load
from research.general.orbits.orbits import sample

MARKER = band(56, 9)
SITE = -1066
COVER = 9800


@dataclass(frozen=True)
class Result:
    backend: str
    ticks: int
    hits: tuple[int, ...]
    launch: str
    flips: tuple[tuple[int, int], ...]


def alarm(b=1, backend="auto", veto=None):
    row = load(b)
    if veto is not None and (not b or veto not in range(4)):
        raise ValueError("expected an occupied contact numbered 0 through 3")
    flips = () if veto is None else (CONTACTS[veto],)
    windows = [(t, SITE, len(MARKER)) for t in range(COVER)]
    windows.append((COVER, -1834, 769))
    name, values = sample(row, windows, backend, flips=flips)
    if values.pop() != "10"*384+"1":
        raise AssertionError("failed to recover the stripe")
    # The generic sample API observes a tick before its edit.
    # Here the detector tests the row including any flip on that tick.
    for t, j in flips:
        if SITE <= j < SITE+len(MARKER):
            k = j-SITE
            w = values[t]
            values[t] = w[:k]+str(1-int(w[k]))+w[k+1:]
    hits = tuple(t for t, w in enumerate(values) if w == MARKER)
    if hits != ((6255,) if b and veto is None else ()):
        raise AssertionError(("unexpected hit schedule", hits))
    return Result(name, COVER, hits, values[6255], flips)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("b", type=int, nargs="?", default=1)
    p.add_argument("--backend", default="auto")
    p.add_argument("--veto", type=int, choices=range(4))
    print(alarm(**vars(p.parse_args())))
