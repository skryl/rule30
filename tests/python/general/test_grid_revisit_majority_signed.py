import unittest
from itertools import product

from research.general.grid_revisit import grid_revisit_majority_signed as s
from research.general.orbits.orbits import EXE


class SignedTest(unittest.TestCase):
    def test_one_pin(self):
        p = "AAEOAOESSS"
        layout = s.layout(p)
        self.assertEqual(len(set(layout.pins)), len(p))
        self.assertEqual(len(layout.template), 73+246*len(p))
        base = layout.load("0"*len(p))
        self.assertEqual(base.start, -s.date(len(p)))
        self.assertEqual(base.start+len(base.data)-1, s.center(len(p)))
        self.assertEqual((base.left, base.right), ("0", "0"))
        for j, pin in enumerate(layout.pins):
            row = layout.load("0"*j+"1"+"0"*(len(p)-j-1))
            self.assertEqual(row[pin], 1)
            changed = [row.start+i for i, (a, b) in enumerate(zip(row.data, base.data)) if a != b]
            self.assertEqual(changed, [pin])
        with self.assertRaises(ValueError):
            layout.load("0")
        with self.assertRaises(ValueError):
            s.layout("NO")
        with self.assertRaises(ValueError):
            list(s.expected("S", "1"))

    def check_run(self, p, bits, backend="auto"):
        x = s.layout(p).load(bits)
        engine, visits = s.observe(x, len(p), backend=backend)
        result = list(s.expected(p, bits))
        self.assertEqual([v.value for v in visits], result)
        self.assertEqual([v.positive for v in visits], [v > 0 for v in result])
        self.assertEqual(visits[-1].site, 0)
        self.assertEqual(visits[-1].tick, s.date(len(p)))
        self.assertEqual(s.answer(x, len(p), backend=backend), (engine, int(result[-1] > 0)))
        return visits

    def test_short_reference(self):
        self.check_run("", "", backend="python")
        self.check_run("E", "0", backend="python")

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_all_orders(self):
        for cmd in s.CODES:
            for bits in product("01", repeat=3):
                if cmd == "S" and bits == ("0", "0", "1"):
                    continue
                self.check_run("AA"+cmd, "".join(bits))

    @unittest.skipUnless(EXE.is_file(), "needs orbit_fast")
    def test_armed(self):
        p = "AO"+("O"*20)+"S"
        quiet = self.check_run(p, "0"*len(p))
        live = self.check_run(p, "1"+"0"*(len(p)-1))
        self.assertEqual(quiet[-1].value, 0)
        self.assertEqual(live[-1].value, 43)
        self.check_run("AAEOAOESSS", "1100100111")
        self.check_run("A"*17+"S"*17, "1"*34)


if __name__ == "__main__":
    unittest.main()
