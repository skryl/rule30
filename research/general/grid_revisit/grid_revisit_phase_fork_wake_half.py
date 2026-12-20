"""Divide the incoming delay by two and gate a bit carried behind its pulse."""

from research.general.lamp_stop.octave_half import cycle, flight
from research.hidden_tile.follow.hidden_tile_follow_phase import pair

WIDTH = 269
SEED = 0x90C26F715B6DB4AE8C7F82F4F3F6E78A05F8BBB79522B180C0CD97A3E55F4F6F3CE


def receiver():
    return cycle(SEED, WIDTH, [pair(18+i) for i in range(34)], 68)


def code(odd, d):
    return 0x51EB if odd else 0x1B0B + (int(d) << 16)
