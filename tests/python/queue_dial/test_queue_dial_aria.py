from itertools import product
import unittest

from research.general.orbits.orbits import EXE
from research.queue_dial.aria.queue_dial_aria import replay, verify, voltage


class Aria(unittest.TestCase):
    def test_echoes(self):
        for n in range(9):
            for w in product("01", repeat=n):
                for j in (0, 10, 70):
                    for k in (0, 1, 17, 300):
                        self.assertEqual(voltage(j, "".join(w), k), w[0] if w else "1")

    def test_appointments(self):
        self.assertEqual(verify("0", "0", 40), [10, 30])
        self.assertEqual(verify("0", "1", 40), [30])
        self.assertEqual(verify("0", "00", 80), [50, 70])

    @unittest.skipUnless(EXE.is_file(), "native orbit runner needed for long checks")
    def test_receipt(self):
        for flag in (False, True):
            self.assertEqual(replay(10, flag)[1:], ((1535, 3194), (1484, 3143), (1485, 3142),
                                                    5440, (19630 if flag else None, None, None, 7794)))
