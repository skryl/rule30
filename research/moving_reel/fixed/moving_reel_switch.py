"""Diagnostic storage reversal after a chosen number of real returns."""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.cyclic.scan_twin.cyclic_scan_twin import validate
from research.moving_reel.fixed.moving_reel_fixed import COLUMN, PERIOD, SITE, TICK, board, date, end, match, pattern
from research.moving_reel.station.moving_reel_station import literal
from research.general.orbits.orbits import sample


@dataclass(frozen=True)
class Intervention:
    backend: str
    site: int
    tick: int
    stored: str
    copied: str
    starts: tuple


def replay(a, n, k, backend="auto", *, full=False):
    """Only the storage cell at SITE is flipped, after the sample at the edit tick."""
    if a not in (0, 1) or n < 0 or not 1 <= k <= 8+n:
        raise ValueError("expected a bit, nonnegative delay and turn 1 through 8 + delay")
    seed = board(f"{a}1101", n, backend, full=full)
    tick = TICK+PERIOD*k
    checks = {(11, -1): str(1-a), (TICK+14, SITE-6): str(a)}
    for j in range(1, 9+n):
        t = TICK+PERIOD*j
        checks[t, SITE] = literal(f"00{a ^ (j > k)}")
        checks[t+14, SITE-6] = str(a ^ (j >= k))
    points = [(t, COLUMN, 1) for t in range(end(n)+1)]
    points.extend((t, i, len(v)) for (t, i), v in checks.items())
    points.sort()
    name, values = sample(seed, points, backend, flip=(tick, SITE))
    column, stored, copied = [], [], []
    for (t, i, _), v in zip(points, values):
        if i == COLUMN:
            column.append(v)
            continue
        validate(v, checks[t, i], (t, i))
        if i == SITE:
            stored.append(v[0])
        elif i == SITE-6 and t > TICK+14:
            copied.append(v)
    hits = match("".join(column), pattern(backend))
    validate(hits, (date(n),) if a else (), "switched reports")
    return Intervention(name, SITE, tick, "".join(stored), "".join(copied), hits)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--delay", type=int, default=0)
    parser.add_argument("--turn", type=int, default=4)
    parser.add_argument("--full", action="store_true")
    args = parser.parse_args()
    try:
        for a in (0, 1):
            print(a, replay(a, args.delay, args.turn, full=args.full))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
