"""One stationary column of the protected, growing Compass counter."""
import argparse
from typing import NamedTuple

from research.compass.four_alarm.compass_four_alarm import install
from research.general.orbits.orbits import sample


class Events(NamedTuple):
    """Completion ticks of three tests on the same column."""

    window: int | None
    change: int | None
    drop: int | None


def events(bits):
    """A finite replay. None means no report within the supplied samples."""
    if set(bits) - {"0", "1"}:
        raise ValueError("expected binary samples")
    window = change = drop = None
    for t in range(7, len(bits)):
        if window is None and bits[t-7:t+1].count("0") != 1:
            window = t
        if t >= 8:
            if change is None and bits[t-8] != bits[t]:
                change = t
            if drop is None and bits[t-8] + bits[t] == "10":
                drop = t
    return Events(window, change, drop)


def replay(x, y, ticks=64, backend="auto"):
    """Observe site 7 on every tick through the display limit, inclusive."""
    row = install(x, y, backend)
    engine, cells = sample(row, ((t, 7, 1) for t in range(ticks+1)), backend)
    bits = "".join(cells)
    return engine, bits, events(bits)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("x", type=int, choices=range(4))
    parser.add_argument("y", type=int)
    parser.add_argument("--ticks", type=int, default=64)
    parser.add_argument("--backend", default="auto",
                        choices=["auto", "scalar", "avx2", "avx512", "python"])
    args = parser.parse_args()
    engine, bits, reports = replay(args.x, args.y, args.ticks, args.backend)
    print(engine, "site 7 through tick", args.ticks)
    print(bits)
    print(reports)
