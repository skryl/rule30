import unittest

from research.compass.overview import compass


class CompassTest(unittest.TestCase):
    def test_opposite_motion(self):
        self.assertEqual([r[5] for r in compass.observe("1001")],
                         [3, 80, 162, 244, -477])

    def test_late_gate(self):
        for switch in (0, 1):
            for c in (12, 13):
                self.assertEqual(compass.probe(str(switch)+"101", c, 0, 1),
                                 ((switch, 0, int(c > 12)), switch ^ int(c > 12)))

    def test_orbits(self):
        compass.check()


if __name__ == '__main__':
    unittest.main()
