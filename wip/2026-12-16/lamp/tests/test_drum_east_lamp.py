import itertools
import unittest

from drum_east_lamp import install, replay


class DrumEastLampTests(unittest.TestCase):
    def test_live(self):
        for a, b in itertools.product(range(2), repeat=2):
            row = install(a, b, 4)
            self.assertEqual((row[209], row[219]), (a, b))
            _, lamps, ports, _ = replay(a, b)
            self.assertEqual(lamps, f"{a}{b}"*2)
            self.assertEqual(ports, lamps)

    def test_causal_both_lanes(self):
        for a, b in itertools.product(range(2), repeat=2):
            _, seen, ports, _ = replay(a, b, lamps=(0, 1), right="1001")
            self.assertEqual(seen, f"{a}{b}{1-a}{1-b}")
            self.assertEqual(ports, f"{1-a}{1-b}"*2)

    def test_port_override(self):
        _, seen, ports, _ = replay(0, 1, lamps=(0,), writes="00")
        self.assertEqual(seen, "0100")
        self.assertEqual(ports, "1100")

    def test_backend(self):
        self.assertEqual(replay(0, 1, 1, lamps=(0,))[1:],
                         replay(0, 1, 1, "python", lamps=(0,))[1:])

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(0, 2)
        with self.assertRaises(ValueError):
            replay(1, 1, 1, lamps=(1,))

