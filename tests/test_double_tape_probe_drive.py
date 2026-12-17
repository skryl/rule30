"""Signed arithmetic from one physical pin and a live unbounded carry test."""

import unittest

from research.double_tape.probe_drive.double_tape_probe_drive import MODES, calibrate, load, replay, seed
from research.general.orbits.orbits import EXE, sample
from research.general.packets.relay import packed


class Drive(unittest.TestCase):
    def test_single_pin(self):
        for mode in MODES:
            for d in range(8):
                x, y = seed(mode, 0, d), seed(mode, 1, d)
                self.assertEqual([x.start+i for i in range(len(x.data))
                                  if x.data[i] != y.data[i]], [-1])

    def test_fast(self):
        for d in range(8):
            for b in (False, True):
                result = replay("fast", b, d, 1, backend="python")[0]
                self.assertEqual(result.result, (d+(1 if b else -1)) % 8)
                self.assertEqual(result.low, result.result % 4)

    def test_directions(self):
        for mode, expected in (("steady", [4, 5, 6, 7]), ("alternate", [4, 3, 4, 3])):
            v = replay(mode, True, 3, 4)
            self.assertEqual([r.result for r in v], expected)

    def test_switching(self):
        turns = (1, 1, 0, 0, 0, 1)
        for mode in MODES:
            v = replay(mode, False, 7, len(turns), commands=turns)
            self.assertEqual([r.plus for r in v], list(turns))
            self.assertEqual([r.result for r in v], [0, 1, 0, 7, 6, 7])

    def test_signed_and_zero(self):
        for mode in ("fast", "steady"):
            for plus in (0, 1):
                c = calibrate(mode, plus, 7)
                values = [c.read(word) for word in c.states]
                self.assertEqual(values, [(i if plus else -i) % 128 for i in range(129)])
                self.assertEqual([i for i, word in enumerate(c.states) if c.screen(word)], [0, 128])
        self.assertEqual(calibrate("steady", True, 6).taps, (-9, -10, -14, -15))
        self.assertEqual(calibrate("steady", False, 6).taps, (-9, -10, -14, -15))

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_full_countdown(self):
        c = calibrate("fast", False, 6)
        row = load("fast", False, 6, 17)
        self.assertEqual(c.read(c.word(row)), 17)
        windows = [(256*n, 256*n+c.start, 23-c.start) for n in range(19)]
        words = [packed(w) for w in sample(row, windows)[1]]
        self.assertEqual([c.read(w) for w in words], [(17-i) % 64 for i in range(19)])
        self.assertEqual([i for i, w in enumerate(words) if c.screen(w)], [17])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            calibrate("fast", True, 2)
        with self.assertRaises(ValueError):
            calibrate("alternate", False, 4)
        with self.assertRaises(ValueError):
            replay("fast", 0, 7, 2, commands=(1,))
        with self.assertRaises(ValueError):
            load("steady", 0, 5, 32)
