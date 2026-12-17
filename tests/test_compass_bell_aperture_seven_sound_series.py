import unittest

from research.compass_bell_seven_sound.tag.compass_bell_aperture_seven_sound_series import layers, replay
from research.general.orbits.orbits import EXE


class Commands(unittest.TestCase):
    def test_ordinary(self):
        r = replay(0, 0, "", extra=75, backend="python")
        self.assertIsNone(r.mark)
        self.assertIsNone(r.fault)
        self.assertGreater(r.visits, 1)
        self.assertEqual(13*r.pulses, r.through+1)

    def test_diagnostic(self):
        r = replay(0, 0, "", edit=15, backend="python")
        self.assertIsNone(r.mark)
        self.assertEqual((r.pulses, r.visits, r.fault), (16, 1, 207))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(0, 0, "", edit=1000)

    @unittest.skipUnless(EXE.is_file(), "requires orbit_fast for long orbits")
    def test_generated(self):
        r = replay(1, 1, "1")
        self.assertEqual((r.pulses, r.visits, r.appends), (24784, 689, 645))
        self.assertEqual((r.mark, r.fault), (24783, 322191))
        s = replay(1, 1, "1", edit=r.mark)
        self.assertEqual(s.mark, r.mark)
        self.assertIsNone(s.fault)
        self.assertGreater(s.through, 460000)

    def test_layers(self):
        k, w, t, f = layers(2, "1")
        self.assertEqual((k, w, f.bit_length()), (260, 66, 810))
        self.assertEqual(f, 130*t+701)
        self.assertEqual(layers(2, "1", 1)[3], f+1677)
        negative = layers(2, "0")
        self.assertEqual(negative[:2], (258, 65))
        self.assertIsNone(negative[3])


if __name__ == "__main__":
    unittest.main()
