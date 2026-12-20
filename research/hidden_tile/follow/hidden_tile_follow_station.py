"""Two successive values at physical site 0 and a third timing choice."""

from argparse import ArgumentParser

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.hidden_tile.follow.hidden_tile_follow_refire import GATES, install as pivot
from research.hidden_tile.overview.hidden_tile import _phase


PLATES = (
    0x10DAC9B436B26E78AF1B9D6B26D0D471B4351C6E7884630E2118C3884630E2118C3884630E2,
    0x275AF150E2118CB884632E2118C38AF150E2BC543884630E2118C3884630E2118C3884630E2,
)


def install(a, b, c):
    """The upper 588 cells are independent of the optional western receiver."""
    if c not in (0, 1):
        raise ValueError("C must be binary")
    return Row(f"{PLATES[c]:0298b}"[::-1] + pivot(GATES["pivot"], a, b).data, -544)


def replay(a, b, c, backend="auto", *, flip=None):
    """The optional single-cell change happens after sampling the designated tick."""
    if flip not in (None, 155, 375):
        raise ValueError("supported interventions are at ticks 155 and 375")
    row = install(a, b, c)
    rays = ((-78, 50, 95), (-246, 50, 248), (-544, 49, 521))
    probes = [(t, 0, 1) for t in (155, 375)]
    windows = sorted(probes+[(t, j+t, 2) for j, _, limit in rays for t in range(limit+1)])
    name, bits = sample(row, windows, backend, flip=(flip, 0) if flip else None)
    cells = dict(zip(windows, bits, strict=True))
    reads = tuple(int(cells[key]) for key in probes)
    changes = []
    for j, p, limit in rays:
        for t in range(limit+1):
            expected = f"{_phase(0, (p+t)%17) & 3:02b}"[::-1]
            actual = cells[t, j+t, 2]
            if actual != expected:
                changes.append((t, expected, actual))
                break
        else:
            raise AssertionError("no break on the monitored interval")
    return name, reads, tuple(changes)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for key in "abc":
        parser.add_argument(key, type=int, choices=(0, 1))
    parser.add_argument("--flip", choices=(155, 375), type=int)
    args = parser.parse_args()
    if args.flip == 375 and (args.a, args.b, args.c) != (0, 0, 1):
        parser.error("the late diagnostic is certified on 001")
    engine, values, breaks = replay(args.a, args.b, args.c, flip=args.flip)
    print(engine, "ordinary orbit" if not args.flip else f"diagnostic flip after tick {args.flip}")
    for t, v in zip((155, 375), values):
        print(f"site 0 at tick {t} reads {v}")
    for ray, (t, old, new) in zip((-78, -246, -544), breaks):
        print(f"ray {ray} first breaks at tick {t}, idle {old}, observed {new}")
