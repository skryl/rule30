"""Late listening on the existing Solo Edge contact, including either internal flip."""

from argparse import ArgumentParser
from itertools import product

from research.double_relay_bobbin_track.post_swing.double_relay_bobbin_track_post_swing import alarms
from research.general.orbits.orbits import sample
from research.quick_library.steer.quick_library_steer import bits, WEST_TAIL
from research.general.rule30.rule30 import Row, binary
from research.watch_head_canal.solo_edge.watch_head_canal_solo_edge import SOURCE


def horizon(site, cut):
    """Cover either westbound marker from the long rack after arming at cut."""
    if site < 137 or cut < 0:
        raise ValueError("expected site >= 137 and a nonnegative restart")
    # At 638 the marker is at site+58. It reaches site+45 after
    # 131 more ticks or site+46 after 142 more ticks.
    k = max((site+46-3+18)//19, (cut-769+64)//65)
    return 780+65*k+(3-(site+45)+19*k)+11


def replay(value, cut=0, *, site=137, flip=0, suffix="", backend="auto"):
    """Clock starts at the selected contact, with no Track prefix in this replay."""
    if value not in (0, 1) or flip not in (0, 396, 440):
        raise ValueError("expected a bit and flip at 0 (omit), 396 or 440")
    stop = horizon(site, cut)
    change = {0: None, 396: (396, site+188), 440: (440, site+164)}[flip]
    row = Row(bits(SOURCE, 342)+str(int(value))+binary(suffix), site, WEST_TAIL)
    windows = [(t, -2, 3) for t in range(cut, stop+1)]
    engine, trace = sample(row, windows, backend, flip=change)
    hits = [cut+t for t in alarms(trace)]
    if bool(hits) != (bool(value) == bool(flip)):
        raise AssertionError("wrong branch at the stationary listener")
    return engine, hits[0] if hits else None


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--start", type=int, default=0)
    cli.add_argument("--site", type=int, default=137)
    args = cli.parse_args()
    for bit, tick in product((0, 1), (0, 396, 440)):
        print(bit, tick, replay(bit, args.start, site=args.site, flip=tick))
