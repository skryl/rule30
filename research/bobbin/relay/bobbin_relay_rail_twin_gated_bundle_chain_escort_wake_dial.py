"""Raw modular readout at fixed offsets on speed-one paths.

The trajectories are calibrated at launch. The finite codebook gives
a residue from consecutive packets without comparing their timestamps.
The windows themselves still have to be selected at clock turns.
"""

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort import (
    periodic,
)
from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_chain_escort_wake import (
    dimensions,
)
from research.general.orbits.orbits import sample


def east(i):
    return 12186+2932*max(0, i-500)


def first(g, d, i):
    if i < 0:
        raise ValueError("negative argument")
    return 15*d*i+2*dimensions(g, d)[1]*i


def rightmost(a, b):
    if not a or len(a) != len(b) or set(a+b) - set("01"):
        raise ValueError("expected two equal-width binary strips")
    for j, (x, y) in enumerate(zip(reversed(a), reversed(b))):
        if x != y:
            return j
    raise ValueError("no difference within the sampled strip")


def packet(bits, offsets):
    return "".join(bits[-r-1] for r in offsets)


def read(chart, earlier, later):
    """No dates, positions or source values appear here."""
    return (chart.index(later)-chart.index(earlier)) % len(chart)


def replay(g, lines, i, width, backend="auto"):
    if not 1 <= width <= 3:
        raise ValueError("this short experiment samples one through three digits")
    d = len(lines)
    t = dimensions(g, d)[1]
    gap = 3*t
    start = first(g, d, i)
    size = 1 << width
    calibration = [gap*(1 << j) for j in range(width)]
    dates = [start+gap*j for j in range(size+1)]
    all_dates = sorted({0, *dates, *calibration})
    # Only rays 0 through 31 near the eastern edge enter this experiment.
    # The native implementation skips the blank eastern suffix.
    windows = [(u, east(d*i)+u-31, 32) for u in all_dates]
    name, bits = sample(periodic(g, lines, d*i), windows, backend)
    raw = dict(zip(all_dates, bits))
    offsets = tuple(rightmost(raw[0], raw[u]) for u in calibration)
    if tuple(sorted(set(offsets))) != offsets:
        raise RuntimeError("unordered readout paths")
    marks = [packet(raw[u], offsets) for u in dates]
    chart = marks[:size]
    if len(set(chart)) != size or marks[-1] != marks[0]:
        raise RuntimeError("the residue code is not a cycle")
    for a, before in enumerate(marks):
        for b, after in enumerate(marks):
            if read(chart, before, after) != (b-a) % size:
                raise RuntimeError("incorrect decoded difference")
            for q in range(width+1):
                same = before[:q] == after[:q]
                if same != ((b-a) % (1 << q) == 0):
                    raise RuntimeError("incorrect divisibility test")
    return name, offsets, dates[-1], chart


if __name__ == "__main__":
    for case in [(5, ((3, 1),), 0, 3), (6, ((4, 1), None), 0, 2)]:
        print(case, replay(*case), flush=True)
