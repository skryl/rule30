"""Finite collisions in the direct nine-label extension of Holly.Home."""

import unittest

from research.hidden_tile.holly.hidden_tile_holly import ENTRY, PHASES
from research.hidden_tile.holly_home.hidden_tile_holly_home import FACE, LABEL, PATCH, SEND, stock
from research.general.packets.relay import evolve


def periodic(start, width):
    return sum(stock(start+j) << j for j in range(width))


def launch(phase, t=227):
    # Blank east, all 25 original commands and the 1280-cell spacer.
    v = PHASES[phase]
    for q in SEND:
        v = evolve((v << 19) | q, 13)
    pulse = evolve(v << 1280, 640)
    initial = (pulse << 732) | (PATCH << 703) | periodic(73-732, 703)
    actual = evolve(initial, t)
    expected = periodic(73-732+11*t, 732)
    return (actual ^ expected) & ((1 << (732-255+2))-1)


def message(m):
    # The jam prefix, continued by the periodic stock except for one defect.
    wait = 9*m
    calm = FACE | (periodic(93, 700) << 426)
    jam = evolve(calm, wait) ^ (1 << (426+2*m))
    return evolve(jam, 314-wait) & ((1 << 24)-1)


class DirectExtension(unittest.TestCase):
    def test_launch_collision(self):
        self.assertNotIn(0, ENTRY)
        self.assertEqual(LABEL[ENTRY.index(6)], 4)
        for phase in (0, 6):
            self.assertEqual(launch(phase), 1 << (732-255))

    def test_receiver_collision(self):
        self.assertEqual([message(i) for i in range(9)],
                         [14692431, 2175745, 11808021, 4814705, 10079645,
                          1328841, 5012553, 11652041, 11652041])


if __name__ == "__main__":
    unittest.main()
