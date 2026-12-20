import unittest

from research.general.lamp_stop import meter_compare as c
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class MeterCompare(unittest.TestCase):
    def test_disjoint_fields(self):
        x, a, b, both = (c.install(*pair) for pair in
                         (("00", "00"), ("11", "00"), ("00", "11"), ("11", "11")))
        for k in range(2):
            for row, left, right in ((x, 0, 0), (a, 1, 0), (b, 0, 1), (both, 1, 1)):
                self.assertEqual((row[89+76*k], row[64+76*k]), (left, right))
        for j in range(-20, 340):
            self.assertTrue(a[j] == x[j] or b[j] == x[j])
            self.assertEqual(both[j], x[j] ^ a[j] ^ b[j])

    def test_domains(self):
        self.assertEqual(c.execute("", "", backend="python")[1:], (0, None))
        for pair in (("0", "00"), ("1", "2"), ("ab", "10")):
            with self.assertRaises(ValueError):
                c.install(*pair)

    def check_case(self, p, q, backend="auto"):
        expected = (p > q) - (p < q)
        k = next((j for j in range(len(p)) if p[j] != q[j]), None)
        tick = None if k is None else 102+120*k+10*int(p[k])
        self.assertEqual(c.execute(p, q, backend=backend)[1:], (expected, tick), (p, q))

    def test_scalar(self):
        for p in ("00", "11", "10", "01"):
            for q in ("00", "11", "10", "01"):
                self.check_case(p, q, "python")

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast for exhaustive and long comparisons")
    def test_native(self):
        for p in words(4):
            for q in words(4):
                if len(p) == len(q):
                    self.check_case(p, q)
        s = "00101101"*16
        self.check_case(s+"01", s+"10")
        self.check_case(s+"10", s+"01")
        _, hit, _ = c.listen(c.install(s, s), 20000)
        self.assertIsNone(hit)

    def test_intervention(self):
        for p, q in (("01011", "01100"), ("01101", "01010")):
            for k in (0, 1):
                _, (tick, site, bit), hit = c.intervene(p, q, k, backend="python")
                self.assertEqual(tick, 78-48*k)
                self.assertEqual(site, 20+76*(k+1)+tick-2)
                self.assertEqual(bit, int(q[2]))
                self.assertEqual(hit, (342+10*bit, bit))
        for k in (-1, 1, 2):
            with self.assertRaises(ValueError):
                c.intervene("01", "00", k)
        with self.assertRaises(ValueError):
            c.intervene("01", "01", 0)
