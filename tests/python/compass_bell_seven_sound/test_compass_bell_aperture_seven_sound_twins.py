import unittest

from research.compass_bell_seven_sound.twins.compass_bell_aperture_seven_sound_twins import PROGRAM, compare, tape


class TwinsTests(unittest.TestCase):
    def test_every_short_cut(self):
        self.assertEqual(sum(map(len, PROGRAM.rules)), 25)
        for a in range(6):
            for b in range(6):
                for d in range(4):
                    _, history = compare(a, b, d)
                    self.assertEqual(not history[-1].word, a % (2**d) != b % (2**d))

    def test_many_generations(self):
        _, history = compare(48, 80)
        for i in range(5):
            self.assertEqual(history[i].word, tape(48 >> i, 80 >> i))
            self.assertGreater(history[i].writes, 0)
        self.assertFalse(history[-1].word)

    def test_perpetual_generation(self):
        _, history = compare(12, 12)
        self.assertEqual(history[-1].word, tape(0, 0))
        self.assertEqual(history[-2].word, tape(0, 0))
        self.assertEqual(history[-2].writes, 2)

    def test_one_more_inspection(self):
        self.assertTrue(compare(20, 12, 3)[1][-1].word)
        self.assertFalse(compare(20, 12, 4)[1][-1].word)


if __name__ == "__main__":
    unittest.main()
