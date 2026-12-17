from itertools import product
from unittest import TestCase

from research.copper.cadence.copper_cadence import check, request, start_at
from research.copper.chant.copper_chant import relay


class TestCadence(TestCase):
    def test_resume(self):
        for k in range(7):
            for z in map("".join, product("01", repeat=k)):
                for n in (0, 1, 8):
                    check("010", n, z)
        for p in ("", "000", "101"*30):
            check(p, 12, "011001011101")

    def test_missed_continuation(self):
        self.assertEqual(check("010", 0, "000")[:3], (start_at(0, "000")+210,
            start_at(0, "000")+220, start_at(0, "000")+260))
        self.assertEqual(check("010", 0, "010"), ())
        self.assertNotEqual(request(0, "000"), request(0, "010"))

    def test_plate(self):
        # Independent finite local replay from contact, not the huge earlier cone.
        for tail in ("00", "11", "100101"):
            for b in (0, 1):
                self.assertEqual(relay(4, b, tail)[1], 589 if b else None)
