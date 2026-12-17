"""Five local detectors replayed on the same unedited Copper Lyre board.

All tests run at every tick. The first two use fixed sites. The other three
move with known functions of raw time alone. The source word is accessed
only during board construction and a separate audit after sampling.
"""
from argparse import ArgumentParser
from dataclasses import dataclass

from research.copper.lyre.copper_lyre import FLAG, encode, padding, schedule
from research.general.orbits.orbits import sample

QUIET = ("1110110", "1000101", "0101101", "1101001", "0001111", "0011000",
         "0110101", "0100101", "1111101", "1000001", "0100011")
TILE = "0001" + FLAG


def site(tick):
    """One moving sample. Always between tick+14 and tick+582."""
    return tick + 582 - ((40*tick + 132) % 572)


def needle(tick):
    """One raw sample, always within two cells of the origin."""
    r = tick % 11
    return 1 if r == 0 else -1 if r == 5 else 2


def flash(snapshot):
    """One row, sites -4 through +2, in increasing spatial order."""
    return snapshot not in QUIET


def monitor(past, current):
    """Two snapshots eleven ticks apart, using only sites 1 and 2."""
    return past[-2:] != current[-2:]


@dataclass(frozen=True)
class Replay:
    backend: str
    through: int
    pair: int | None
    flashes: tuple[int, ...]
    changes: tuple[int, ...]
    reports: tuple[int, ...]
    highs: tuple[int, ...]
    flags: tuple[int, ...]
    first_snapshot: str | None


def observe(row, through, backend="auto"):
    """Observe all five detectors without an input schedule or edits."""
    if through < 0:
        raise ValueError("expected a nonnegative horizon")
    windows = (request for t in range(through+1)
               for request in ((t, -4, 7), (t, site(t), 1), (t, t+577, 12)))
    engine, raw = sample(row, windows, backend)
    stationary, single, straight = raw[::3], raw[1::3], raw[2::3]
    flashes = tuple(t for t, s in enumerate(stationary) if flash(s))
    changes = tuple(t for t in range(11, through+1)
                    if monitor(stationary[t-11], stationary[t]))
    pair = next((t for t in range(1, through+1)
                 if stationary[t-1][-1] == stationary[t][-1] == "0"), None)
    reports = tuple(t for t, s in enumerate(stationary) if s[4+needle(t)] == "0")
    return Replay(engine, through, pair, flashes, changes, reports,
                  tuple(t for t, b in enumerate(single) if b == "1"),
                  tuple(t for t, s in enumerate(straight) if s == TILE),
                  stationary[flashes[0]] if flashes else None)


def first(events):
    return events[0] if events else None


def check_late(events, arrival, through, lookback=0, bound=52):
    """Check each complete deadline window in the replay."""
    i = 0
    for start in range(arrival, through+1):
        deadline = start + (start-arrival)//2 + bound
        if deadline > through:
            break
        while i < len(events) and events[i] < start+lookback:
            i += 1
        if i == len(events) or events[i] > deadline:
            raise AssertionError(("late reader", start, deadline, lookback))


def replay(word, extra=512, backend="auto", *, long=False):
    if extra < 0:
        raise ValueError("expected a nonnegative extension")
    row = encode(word, long)
    n = len(word)
    pad = padding(n, long)
    through = 1194 + 1716*(pad+n) + extra
    result = observe(row, through, backend)
    # Audit only. No information from the source interpreter is passed
    # to the detectors or used to choose the replay length.
    heads = tuple(h for h in schedule(word, long) if h.head == FLAG)
    p = pad+word.index("1")+1 if "1" in word else None
    arrival = 1194+1716*p if p else None
    contact = 572*p+11 if p else None
    if (result.pair, first(result.flashes), first(result.changes), first(result.reports)) != (arrival,)*4:
        raise AssertionError(("stationary", word, arrival))
    if (first(result.highs), first(result.flags)) != (contact,)*2:
        raise AssertionError(("moving", word, contact))
    if bool(heads) != bool(p):
        raise AssertionError(("source", word))
    if p is not None:
        if not long and (heads[-1].tick, heads[-1].site) != (contact, contact+581):
            raise AssertionError(("flag position", heads[-1]))
        check_late(result.flashes, arrival, through)
        check_late(result.changes, arrival, through, 11)
        check_late(result.reports, arrival, through, bound=56)
    return result


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("word", nargs="?", default="011")
    cli.add_argument("--extra", type=int, default=512, help="ticks beyond the last possible arrival")
    cli.add_argument("--long", action="store_true")
    cli.add_argument("--backend", default="auto")
    opts = cli.parse_args()
    result = replay(opts.word, opts.extra, opts.backend, long=opts.long)
    print(result.backend, "through", result.through, "site-2 pair", result.pair,
          "first snapshot", result.first_snapshot)
    for name in ("flashes", "changes", "reports", "highs", "flags"):
        times = getattr(result, name)
        print(name, len(times), "first dates", times[:12])


if __name__ == "__main__":
    main()
