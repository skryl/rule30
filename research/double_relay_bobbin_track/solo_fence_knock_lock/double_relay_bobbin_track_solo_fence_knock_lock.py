"""Exhibit finite witnesses against a proposed western period."""
from research.double_relay_bobbin_track.solo_fence.double_relay_bobbin_track_solo_fence import SITE, _pilot, flash
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row


def defect(row, start, stop, period):
    """First disagreement at depths in [start, stop)."""
    if period <= 0 or not 0 <= start <= stop:
        raise ValueError("bad depth interval or period")
    return next((d for d in range(start, stop)
                 if row[SITE - d] != row[SITE - d - period]), None)


def carrier(east=""):
    """Install the ten-tick pilot forever on a repeating western half."""
    word, _ = _pilot("", "", 154, 155)
    return Row(east, SITE + 1, left=word)


def column(row, end):
    return "".join(sample(row, [(t, SITE, 1) for t in range(end)], "python")[1])


def interrupt(depth, east=""):
    """Complement a single physical cell in an otherwise repeating west."""
    if depth < 0:
        raise ValueError("negative depth")
    base = carrier(east)
    word = "".join(str(base[SITE - d] ^ (d == depth)) for d in range(depth, -1, -1))
    shift = (depth + 1) % 155
    return Row(word + east, SITE - depth, left=base.left[shift:] + base.left[:shift])


if __name__ == "__main__":
    for horizon in (310, 621, 1000):
        row = interrupt(horizon, "1001")
        bits = column(row, horizon + 1)
        first = next(t for t, v in enumerate(bits) if int(v) != flash(t))
        print(horizon, first, defect(row, 0, horizon + 1, 155))
