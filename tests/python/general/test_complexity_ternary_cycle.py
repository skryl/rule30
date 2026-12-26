from itertools import product
from unittest import TestCase, skipUnless

from research.general.complexity.succinct import Copies, Join, Lit, encode
from research.general.complexity.ternary_cycle import Cycle, install, replay
from research.general.orbits.orbits import EXE


class TernaryCycleTest(TestCase):
    def test_layout(self):
        for x, y, z in product(range(2), repeat=3):
            s = install(*map(lambda k: Lit(str(k)), (x, y, z)))
            self.assertEqual([s.symbol(i) for i in range(5)],
                             [(x, y, 0), (1, 1, z), (0, 0, 0), (0, 0, 0), (0, 0, 0)])

    def test_repeat(self):
        n = 1 << 148
        words = (Copies(n, Lit("01")), Copies(n+1, Lit("1")),
                 Join(Copies(n, Lit("0")), Lit("11")))
        s = install(*words)
        self.assertLessEqual(len(s.code()), 12*sum(len(encode(w)) for w in words))
        self.assertEqual(s.symbol(4*n), (0, 1, 0))
        self.assertEqual(s.symbol(4*n+1), (1, 1, 1))
        self.assertEqual(s.symbol(4*n+4), (1, 0, 0))
        self.assertEqual(s.symbol(4*n+5), (1, 0, 1))
        self.assertEqual(s.symbol(8*n+1), (0, 0, 0))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_absent(self):
        name, visits = replay(Lit("1"), Lit("1"), Lit(""), 1)
        self.assertIn(name, ("avx512", "avx2"))
        self.assertEqual(visits, [Cycle(0, 0, 1, 0, 0)])

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_blank(self):
        _, visits = replay(Lit(""), Lit(""), Lit(""), 1)
        self.assertEqual(visits, [Cycle(0, 0, 0, 0, 0)])
