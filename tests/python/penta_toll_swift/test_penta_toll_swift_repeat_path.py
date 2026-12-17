"""The same moving one-bit test through startup, clock, flight and reset."""
import unittest

from research.general.orbits import orbits
from research.general.branches.branch import INVERSE_EXE
from research.penta_toll_swift.overview.penta_toll_swift import install
from research.penta_toll_swift.repeat.penta_toll_swift_repeat_path import CERT, PERIOD, path, source


@unittest.skipUnless(INVERSE_EXE.is_file(), "build preload_fast for the raw path checks")
class PathTest(unittest.TestCase):
    def test_certificate(self):
        self.assertEqual(CERT.read_text(), source())

    def test_extent(self):
        with self.assertRaises(ValueError):
            path(-1)
        row = tuple(map(path, range(PERIOD)))
        self.assertEqual((len(set(row)), min(row), max(row)), (7267, -17264, -21))
        self.assertEqual(row[11561], -5590)
        self.assertTrue(all(path(t + PERIOD*10**12) == x for t, x in enumerate(row)))

    @unittest.skipUnless(orbits.EXE.is_file(), "build orbit_fast for multi-turn checks")
    def test_every_tick(self):
        # Include a further slot of western supply beyond the sampled cone.
        program = (("stop", False), ("triple", True), ("skip", False))
        samples = [(t, path(t), 1) for t in range(4*PERIOD)]
        for bit in (0, 1):
            row = install("101001", program, q=0, b=bit)
            self.assertLessEqual(row.start, min(j-t for t, j, _ in samples))
            _, raw = orbits.sample(row, samples)
            self.assertEqual([i for i, v in enumerate(raw) if v == "0"], [11561] if bit else [])
