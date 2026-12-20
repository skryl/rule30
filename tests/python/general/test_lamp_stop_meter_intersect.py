import unittest
from itertools import product

from research.general.lamp_stop import meter_intersect as m
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class MeterIntersection(unittest.TestCase):
    def check(self, p, q, backend="auto"):
        k = next((j for j, pair in enumerate(zip(p, q)) if pair == ("1", "1")), None)
        self.assertEqual(m.execute(p, q, backend=backend)[1:],
                         (k, None if k is None else 102+150*k), (p, q))

    def test_fields(self):
        base = m.install("0", "0")
        for a, b in product("01", repeat=2):
            row = m.install(a, b)
            self.assertEqual((row[78], row[61]), (int(a), int(b)))
            for j in range(-71, 272):
                if (a == "0" or not 62 <= j <= 81) and (b == "0" or not 42 <= j <= 61):
                    self.assertEqual(row[j], base[j])
            self.check(a, b, backend="python")

    def test_width(self):
        self.check("", "1011")
        self.check("100", "011001101")
        with self.assertRaises(ValueError):
            m.install("2", "")

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast to run long intersections")
    def test_native(self):
        for p, q in product(words(3), repeat=2):
            self.check(p, q)
        u = "010"*36
        v = "001"*36
        self.check(u+"1", v+"1")
        self.assertIsNone(m.listen(m.install(u, v), 20000)[1])

    @unittest.skipUnless(EXE.is_file(), "build orbit_fast to run compiled tables")
    def test_table(self):
        letters = [3, 0, 1, 2, 0, 3, 1, 0]
        p = "".join(str(int(j == x)) for x in letters for j in range(4))
        for first in range(len(letters)+1):
            # Ask for a different letter before 'first', then the actual letter.
            tables = ["".join(str(int(j == (x+(i < first)) % 4)) for j in range(4))
                      for i, x in enumerate(letters)]
            expected = None if first == len(letters) else 4*first+letters[first]
            self.assertEqual(m.execute(p, "".join(tables))[1], expected)
