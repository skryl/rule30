"""Unscheduled stationary borrow reports on independent pairs of bits."""

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row, binary
from research.hidden_tile.restart.hidden_tile_restart import _inverse

SITE = -3
WORD = "001"
PERIOD = 28


def install(entries, *, east="0"):
    """Entries are two-character binary strings, enabled bit first.

    The eastern half can be arbitrary. The default encodes the fixed
    periodic exteriors from LampStopBorrowBellList. No borrow, alarm tick,
    or state trajectory is used in installation.
    """
    patch = "1"
    for pair in reversed(tuple(entries)):
        a, b = binary(pair)
        patch = _inverse(patch, PERIOD, "21") + "01"*12 + b + "00" + a
    return Row(patch, 1-len(patch), "01", east)


def replay(entries, *, east="0", extra=56, flip=None, backend="auto"):
    """Return engine, observed pairs, active-low results and every hit.

    Optional flip=(record, site) toggles site 0 or -3 at that record's
    entrance, after the pair has been observed. Records are zero-based.
    """
    entries = tuple(entries)
    row = install(entries, east=east)
    if extra < 0:
        raise ValueError("negative extra time")
    change = None
    if flip is not None:
        n, i = flip
        if not 0 <= n < len(entries) or i not in (0, SITE):
            raise ValueError("expected an entry index and site 0 or -3")
        change = (PERIOD*n, i)
    samples = [(t, SITE, 4) for t in range(PERIOD*len(entries)+extra+1)]
    engine, cells = sample(row, samples, backend, flip=change)
    pairs = tuple(z[3]+z[0] for z in cells[:PERIOD*len(entries):PERIOD])
    results = tuple(z[1] for z in cells[2:PERIOD*len(entries):PERIOD])
    hits = tuple(t for t, z in enumerate(cells) if z[:3] == WORD)
    return engine, pairs, results, hits


if __name__ == "__main__":
    from argparse import ArgumentParser
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("entries", nargs="*", metavar="AB")
    cli.add_argument("--flip", nargs=2, type=int, metavar=("RECORD", "SITE"))
    cli.add_argument("--east", default="0")
    cli.add_argument("--extra", default=56, type=int)
    args = cli.parse_args()
    method, data, raw, times = replay(args.entries, east=args.east, extra=args.extra,
                                      flip=args.flip)
    print(method, "inputs", *data)
    print("raw active-low results", *raw)
    print("stationary hits", *times)
