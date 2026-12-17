import unittest

from research.watch_head_canal.twin_nor_timing.watch_head_canal_twin_nor_timing import layout, program, replay, seed


class TwinNorTimingTests(unittest.TestCase):
    def test_controls(self):
        p = program(2)
        x = seed("00", p)
        y = seed("11", p)
        j = layout(len(p), 0)[3]
        self.assertEqual([x.start+i for i, (a, b) in enumerate(zip(x.data, y.data)) if a != b],
                         [j+6, j+10])

    def test_exhaustion(self):
        a = replay(1, "01")
        b = replay(1, "11")
        self.assertEqual((a.edits, b.edits), ((), ()))
        self.assertEqual((a.stop, a.outlet.local, a.outlet.absolute), (35, 1893, 63942))
        self.assertEqual((b.stop, b.outlet.local, b.outlet.absolute), (38, 1906, 63955))
        self.assertEqual([q.append for q in a.blocks[3:7]], ["0", "1", "1", "0"])

    def test_silent(self):
        for bits in ("00", "10"):
            r = replay(2, bits, commands=310, m=1, right="1110100")
            self.assertEqual(r.generated, "000000"+bits[0]+"100")
            self.assertIsNone(r.stop)
            self.assertEqual(r.outlet.tapes[11:], ("1", "01", "1")*100)
            self.assertIsNone(r.outlet.absolute)

    def test_edits(self):
        for i in ("00", "01", "10", "11"):
            for j in ("00", "01", "10", "11"):
                r = replay(0, i, replace=j)
                self.assertEqual(r.stop, {"01": 23, "11": 26}.get(j))
                self.assertEqual(r.generated, j[0]+"1"+j[1]+"0")

    def test_scalar(self):
        a = replay(0, "11", replace="01")
        b = replay(0, "11", replace="01", backend="python")
        self.assertEqual(a.blocks, b.blocks)
        self.assertEqual((a.outlet.absolute, a.outlet.tapes), (b.outlet.absolute, b.outlet.tapes))

    def test_limits(self):
        with self.assertRaises(ValueError):
            replay(0, "1")
        with self.assertRaises(ValueError):
            replay(-1, "01")
        with self.assertRaises(ValueError):
            replay(0, "01", m=-1)


if __name__ == "__main__":
    unittest.main()
