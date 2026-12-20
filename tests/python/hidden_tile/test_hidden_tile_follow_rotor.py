"""The three pins really move, cycle independently of the detector and can be edited."""

import unittest

from research.general.orbits.orbits import EXE
from research.hidden_tile.follow.hidden_tile_follow_rotor import REST, install, orbit, watch


SETTINGS = [f"{i:03b}" for i in range(8)]


class Rotor(unittest.TestCase):
    def test_common_tape(self):
        base = install(REST)
        self.assertEqual((len(base.left), len(base.right)), (40596, 40596))
        for bits in SETTINGS:
            x = install(bits)
            self.assertEqual((base.left, base.right), (x.left, x.right))
            self.assertEqual(len(x.data), 837)
            self.assertEqual([i for i in range(837) if base[i] != x[i]],
                             [i for i, d, e in zip((345, 347, 348), REST, bits) if d != e])

    def test_register(self):
        for bits in SETTINGS:
            _, contacts = orbit(bits, cycles=16)
            a, b, s = map(int, bits)
            for k, (tick, sample) in enumerate(contacts):
                self.assertEqual(tick, 34*(k//4)+(0, 6, 22, 31)[k % 4])
                self.assertEqual(sample, f"{a}{b}{s}")
                a, b, s = a ^ s, b ^ (1-s), 1-s

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_first_marker(self):
        for bits in SETTINGS:
            a, b, _ = map(int, bits)
            hit = None if bits == REST else (6081, str(int(a or not b)))
            self.assertEqual(watch(bits)[1], hit)

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast")
    def test_late_diagnostic(self):
        for n in (1, 5):
            for bits in SETTINGS:
                a, b, _ = map(int, bits)
                hit = None if bits == REST else (6081+2388*n, str(int(a or not b)))
                self.assertEqual(watch(bits, change_after=n)[1], hit)


if __name__ == "__main__":
    unittest.main()
