import unittest
from itertools import product

from research.copper_guard.reel.copper_guard_reel import GUIDE, install, listen, ranked, replay
from research.copper.dart.copper_dart import walk


class ReelTests(unittest.TestCase):
    def test_local_cones(self):
        # Along a miss the only ten-bit prefixes are 230 and 838.
        for a, tail in product((0, 1), range(256)):
            packet = GUIDE | a << 27 | tail << 28
            self.assertEqual(walk(packet, 13) % 1024, (230, 838)[a])
        # Either eight-bit state forces the same cancel for any higher bits.
        codes = set()
        for tail in range(512):
            bits = 0x45a4 | 838 << 18 | tail << 28
            result = walk(bits, 11)
            self.assertEqual(result % 256, 8)
            codes.add((result >> 7) % 256)
        self.assertEqual(codes, {102, 166})
        for code, tail in product(codes, range(16)):
            self.assertEqual(walk(0x45a4 | code << 18 | tail << 26, 11) % 256, 136)

    def test_scan(self):
        self.assertEqual(tuple(listen("00")), (1,))
        self.assertEqual(tuple(listen("100000000")), ())
        self.assertEqual(tuple(listen("110000000")), (3,))

    def test_ranks(self):
        _, pair, tail, travel = ranked(5)
        for a, b in product((0, 1), repeat=2):
            self.assertEqual(replay(pair[a], a, b, travel, tail)[1:],
                             replay(pair[a], a, b, travel, tail, backend="python")[1:])

    def test_pair_and_cancel(self):
        for travel, gap in ((1, 1), (1, 2), (3, 3), (3, 6), (11, 4), (11, 21)):
            for a, b in product((0, 1), repeat=2):
                _, tick, accepted = replay(gap, a, b, travel, "01110110")
                self.assertEqual(tick % 3, (1, 0, 2)[(b, a, 0).index(0)])
                self.assertEqual(accepted, () if a and b else (tick,))

    def test_turn_assignment(self):
        for gap in (3, 6):
            for a, b, u, v in product((0, 1), repeat=4):
                _, tick, accepted = replay(gap, a, b, 7, "1011", edit=(u, v))
                self.assertEqual(tick % 3, (1, 0, 2)[(v, u, 0).index(0)])
                self.assertEqual(accepted, () if u and v else (tick,))

    def test_dimensions(self):
        for gap in (0, 7):
            with self.assertRaises(ValueError):
                install(gap, 0, 1, 3)
