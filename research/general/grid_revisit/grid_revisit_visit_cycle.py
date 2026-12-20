"""Periodic east, blank west. Repeated arithmetic on one Rule 30 orbit."""

from argparse import ArgumentParser
from dataclasses import dataclass

from research.general.grid_revisit import grid_revisit_visit as visit
from research.general.grid_revisit.grid_revisit_visit_dispatch import SOCKET
from research.general.orbits.orbits import rays, sample
from research.general.rule30.rule30 import Row


def stock(a):
    board = visit.input(0, a, 3, 1)
    return Row(board.data[:-16], board.start+visit.port(0), "0", visit.BEAT[::-1])


def first(a):
    """First pass at or after the 204-tick approach, and its quotient."""
    k = max(0, (a+17-272+8191)//8192)
    return 8192*k+272-a-17, k


@dataclass(frozen=True)
class Operation:
    tick: int
    selector: int
    socket: int
    marker: str
    operand: int
    output: int


def replay(a=255, pairs=2, *, flip=None, backend="auto"):
    """flip=m changes one high result at the end of increment m.

    All later reads come from the same changed orbit. Earlier samples
    include the value at the exact edit location before replacement.
    """
    if a < 0 or pairs < 1 or (flip is not None and not 0 <= flip < pairs-1):
        raise ValueError("need a nonnegative count and full pairs after any edit")
    j, _ = first(a)
    times = [visit.time(j+8192*m+w) for m in range(pairs) for w in (0, 2103)]
    change = None
    if flip is not None:
        u = times[2*flip+1]+23
        change = u, u-35
    return _report(stock(a), times, backend, change)


def detect(a, through, *, backend="auto"):
    """Scan every tick for the launcher, then replay those literal events.

    The horizon ends the search for launchers. Outputs of the final
    launcher can extend up to 13 ticks beyond it.
    """
    row = stock(a)
    engine, hits = rays(row, f"{SOCKET:017b}", through, backend, site=-30)
    if not hits:
        return engine, ()
    return _report(row, [t-10 for t in hits], backend, None)


def _report(row, times, backend, change):
    queries = []
    for t in times:
        queries.append((t+10, t+10-30, 18))
        for d in range(10, 23):
            queries.append((t+d, t+d-30, 2))
            if d == 20:
                queries.append((t+d, t+d-34, 2))
            if d == 21:
                queries.append((t+d, t+d-35, 1))
        queries.append((t+23, t+23-35, 1))
    engine, words = sample(row, queries, backend, flip=change)
    values = iter(int(w, 2) for w in words)
    reports = []
    for t in times:
        plate = next(values)
        marker = ""
        for d in range(10, 23):
            marker += str(min(next(values), 2))
            if d == 20:
                low = next(values)
            if d == 21:
                high = next(values)
        operand = (low & 1) | (high << 1)
        out = (1 ^ (low >> 1)) | (next(values) << 1)
        reports.append(Operation(t+10, plate & 1, plate >> 1, marker, operand, out))
    return engine, tuple(reports)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--west", type=int, default=255)
    target = parser.add_mutually_exclusive_group()
    target.add_argument("--pairs", type=int, default=2)
    target.add_argument("--through", type=int)
    parser.add_argument("--flip", type=int)
    parser.add_argument("--backend", default="auto")
    args = parser.parse_args()
    if args.through is None:
        engine, series = replay(args.west, args.pairs, flip=args.flip, backend=args.backend)
    elif args.flip is not None:
        parser.error("--flip requires a pair index, use --pairs")
    else:
        engine, series = detect(args.west, args.through, backend=args.backend)
    print("runner", engine)
    for row in series:
        print(row)


if __name__ == "__main__":
    main()
