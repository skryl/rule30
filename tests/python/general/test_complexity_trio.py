from unittest import TestCase, skipUnless

from research.general.complexity.succinct import Copies, Join, Lit, encode
from research.general.complexity.trio import BLOCK, PERIOD, Stream, plate
from research.general.orbits.orbits import EXE


class TrioTest(TestCase):
    def test_far(self):
        j = (1 << 177)+109
        v = Join(Copies(j, Lit("0")), Lit("11"))
        s = Stream((v, Copies(1 << 180, Lit("10")), Lit("")))
        self.assertEqual(len(s.code()), 1+sum(len(encode(w)) for w in s.tables))
        for n in (j-1, j, j+1, j+2):
            record = (int(n in (j, j+1)), 1-n % 2, 0)
            self.assertEqual(s.symbol(n), record)
            for d in (0, 7333, 21999, 22714, BLOCK-1):
                i = BLOCK*n+d
                self.assertEqual(s.at(-i-2), int(plate(record)[i % PERIOD]))

    def test_expansion(self):
        for records in (("", "", ""), ("10", "011", "1")):
            s = Stream(tuple(map(Lit, records)))
            x = s.row()
            self.assertEqual((len(x.left), len(x.right)), (PERIOD, 35))
            self.assertEqual(x.start, -1-(PERIOD if records[0] else 0))
            for i in [*range(-25, 75), *range(x.start-6, x.start+6), -2*PERIOD,
                      *(-2-i for i in (0, 714, 21999, 22714, BLOCK-1, BLOCK))]:
                self.assertEqual(x[i], s.at(i))

    @skipUnless(EXE.is_file(), "build orbit_fast")
    def test_stream(self):
        words = ("10001", "10101", "11011", "11111")
        updates = ("101", "010", "001", "000")
        for a in ("0000", "1111"):
            s = Stream((Lit(a), Lit("0011"), Lit("0101")))
            engine, t, outputs = s.replay(5)
            self.assertIn(engine, ("avx512", "avx2"))
            self.assertEqual(t, 1025)
            self.assertEqual(len(outputs), 5)
            for j, (row, update) in enumerate(outputs):
                n = sum(s.symbol(j))
                self.assertEqual((row, update), (words[n], updates[n]))
        z = Stream(s.tables, False)
        self.assertEqual(z.replay()[1:], (None, []))
        with self.assertRaises(ValueError):
            z.replay(0)
