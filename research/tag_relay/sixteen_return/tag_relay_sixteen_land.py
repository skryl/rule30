"""Land the sixteen incoming messages in the moving four-bit store."""

from research.hidden_tile.holly.hidden_tile_holly import word
from research.hidden_tile.holly_four.hidden_tile_holly_four import words
from research.hidden_tile.holly_home.hidden_tile_holly_home import load, preload
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Row
from research.tag_relay.sixteen_return.tag_relay_sixteen_message import MESSAGES


ARRIVE = (15, 9, 14, 12, 4, 13, 11, 5, 8, 10, 1, 6, 2, 0, 3, 7)
LAND = (293701,) + (431285,)*17
TICKS, SITE = 235, -109


def supply(target, backend="auto"):
    """Prepare the shared western continuation and two leading zeros."""
    west = load(LAND, target, backend)
    return preload(west, 1, (0,), backend) + "00"


def replay(i, target="", *, right="0", backend="auto"):
    """Measure the returned shell and the full chosen western suffix."""
    if i not in range(16):
        raise ValueError("expected a phase in 0..15")
    west = supply(target, backend)
    shell = words()[0][ARRIVE[i]]
    row = Row(west + word(MESSAGES[i], 38), -len(west), right=right)
    points = [(1, -1, 38), (TICKS, SITE-len(target), len(target)+len(shell))]
    actual, (first, end) = sample(row, points, backend)
    m = MESSAGES[i]
    if first != word((m << 2) ^ ((m << 1) | m), 38)[:38] or end != target+shell:
        raise AssertionError(("landing", i, first, end))
    return actual, ARRIVE[i]


if __name__ == "__main__":
    for phase in range(16):
        name, landed = replay(phase, "0110110")
        print(f"{name} {phase:2} -> {landed:2}")
