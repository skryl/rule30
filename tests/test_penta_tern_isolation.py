import unittest

from research.compass.four_signed.compass_four_signed import INVERSE_EXE
from research.general.orbits.orbits import EXE
from research.penta.tern_isolation.penta_tern_isolation import inspect, prepared, transmitter, witness


class Isolation(unittest.TestCase):
    def test_turns(self):
        for q in (140453, 402597):
            self.assertIsNone(witness(q))
        self.assertEqual(witness(0x5b355), (0, 3))
        self.assertEqual(witness(0x7f956), (0, 1))
        with self.assertRaises(ValueError):
            witness(0x80000)

    @unittest.skipUnless(EXE.is_file() and INVERSE_EXE.is_file(), "build fast runners")
    def test_limit(self):
        x, y = prepared(1), prepared(4)
        self.assertEqual(x.data[:-21*165], y.data[x.start-y.start:-21*660])
        for k in (0, 5, 29, 58, 98, 160):
            r = inspect(x, k, 164)
            self.assertFalse(r.openings)
            self.assertIsNone(r.first_changed_pin)
            self.assertEqual(r.original[0], r.modified[0])
        self.assertEqual(inspect(x, 5, 20).first_changed_packet, 6)

    def test_live_wire(self):
        for b in (0, 1):
            for k, j in ((5, 11), (6, 16), (13, 40)):
                r = inspect(transmitter(k, j, b), k, j)
                self.assertEqual(r.first_changed_pin, j)
                self.assertEqual(r.first_changed_packet, k+1)
                self.assertEqual([m for m, q in r.openings], list(range(3*j-3, 3*j)))
                self.assertEqual(r.original, str(b)+"01011000")
                self.assertEqual(r.modified, str(1-b)+"01011000")
