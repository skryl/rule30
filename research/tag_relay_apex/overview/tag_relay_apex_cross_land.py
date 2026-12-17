"""Land the sixteen Apex messages in the moving four-bit store."""

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_four.hidden_tile_holly_four import words
from research.hidden_tile.holly_home.hidden_tile_holly_home import load, preload
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay_apex.overview.tag_relay_apex_cross_message import MESSAGES


ARRIVE = (6, 0, 3, 7, 12, 1, 5, 15, 14, 11, 10, 2, 13, 9, 8, 4)
LAND = (453069,) + (431285,)*12
TICKS, SITE = 170, -79


def supply(target, backend="auto"):
    """Prepare the shared western continuation and the initial pair 01."""
    west = load(LAND, target, backend)
    return preload(west, 1, (2,), backend) + "01"


def replay(i, target="", *, right="0", backend="auto"):
    """Measure the returned shell and the full chosen western suffix."""
    if i not in range(16):
        raise ValueError("expected a phase in 0..15")
    west = supply(target, backend)
    shell = words()[0][ARRIVE[i]]
    row = Row(west + word(MESSAGES[i], 38), -len(west), right=right)
    points = [(1, -1, 38), (TICKS, SITE-len(target), len(target)+len(shell))]
    actual, (first, end) = sample(row, points, backend)
    m = (MESSAGES[i] << 2) | 2
    if first != word(m ^ ((m >> 1) | (m >> 2)), 38)[:38] or end != target+shell:
        raise AssertionError(("landing", i, first, end))
    return actual, ARRIVE[i]


if __name__ == "__main__":
    for phase in range(16):
        name, landed = replay(phase, "0110110")
        print(f"{name} {phase:2} -> {landed:2}")
