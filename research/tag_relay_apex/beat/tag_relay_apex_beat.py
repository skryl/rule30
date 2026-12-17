"""One fixed seven-tick detector for the open period-101 Apex lane."""

from argparse import ArgumentParser

from research.hidden_tile.holly_home.hidden_tile_holly_home import stock
from research.general.orbits.orbits import sample
from research.tag_relay_apex.overview.tag_relay_apex_lane import board
from research.tag_relay_apex.launch.tag_relay_apex_launch import TICKS

SITE = -884
EVENT = 2115
MARK = "0111001"
START = EVENT+1-len(MARK)
STARTUP = 0x3ec0dfd1579232be41c90f7de9b594827965de1fa5608efdd8812ab740c10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000382061


def baseline(t):
    if t < 0:
        raise ValueError("expected a nonnegative time")
    if t < TICKS:
        return (STARTUP >> t) & 1
    return stock(-164+10*(t-TICKS))


def starts(s):
    return tuple(k for k in range(len(s)-len(MARK)+1) if s.startswith(MARK, k))


def replay(i, *, right="0", backend="auto", end=EVENT+202):
    """Check every tick, including startup, on the unmodified Rule 30 row."""
    if end < EVENT:
        raise ValueError("trace ends before the decisive tick")
    x = board(i, right=right, backend=backend)
    engine, samples = sample(x, ((t, SITE, 1) for t in range(end+1)), backend)
    actual = "".join(samples)
    changed = tuple(t for t, b in enumerate(actual) if int(b) != baseline(t))
    hits = starts(actual)
    if (changed, hits) != (((EVENT,), (START,)) if i == 5 else ((), ())):
        raise AssertionError((i, changed, hits))
    return engine, changed, hits


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--right", default="0")
    cli.add_argument("--end", type=int, default=EVENT+202)
    args = cli.parse_args()
    print("phase  changed ticks  detector starts")
    for phase in range(16):
        engine, changed, hits = replay(phase, right=args.right, end=args.end)
        print(f"{phase:5}  {str(changed):13}  {hits}")
    print(engine)
