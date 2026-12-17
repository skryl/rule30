import unittest

from research.coupler.flute.coupler_flute import RING, bit, flip, level, note, prepare, recover, replay
from research.general.orbits.orbits import sample


class FluteTests(unittest.TestCase):
    def test_clock(self):
        self.assertEqual(recover(), (325, RING))
        row = prepare()
        _, lines = sample(row, [(t, -325, 650) for t in (0, 16)])
        self.assertEqual(lines[0], "".join(str(bit(i)) for i in range(-325, 325)))
        self.assertEqual(lines[1], lines[0])
        self.assertEqual(replay(row, 32)[1:], ([4]*32, []))

    def test_every_operand(self):
        seen = set()
        for i in range(32):
            word = f"{i:05b}"
            v = level(word)
            _, levels, _ = replay(prepare(word, "101100"), 5)
            self.assertEqual(levels[0], v)
            seen.add(note(v))
        self.assertEqual(len(seen), 5)
        with self.assertRaises(ValueError):
            level("100x0")
        with self.assertRaises(ValueError):
            level("100")

    def test_repeated(self):
        row = prepare("001001", "010")
        self.assertEqual(replay(row, 5)[1:], ([3, 0, 3, 0, 1], [28, 60]))
        for k in range(5):
            self.assertEqual(flip(row, k)[1:], (k in (1, 3), k not in (1, 3)))

    def test_blank(self):
        self.assertEqual(replay(prepare("", "0"), 12)[1:], ([1]*12, []))
        self.assertEqual(replay(prepare("1", "0"), 12)[1:], ([0]+[1]*11, [12]))
