import unittest

from research.compass_queue.flare_drift_cross_fold.compass_queue_flare_drift_cross_fold import parse, replay, source, tape
from research.cyclic.scan.cyclic_scan import PIN
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class TestFold(unittest.TestCase):
    def test_source(self):
        for k in range(5):
            for w in words(6):
                z = source(k, w)
                n = w.count("1")
                self.assertEqual(z.phase, n % 2)
                self.assertEqual(len(z.layers), k+1)
                self.assertEqual(z.layers[0][0], len(tape(k, w)))
                self.assertEqual(z.layers[-1][1], "010"*3+"01"*n)
                self.assertEqual(z.empty, None if n % 2 else (36 << k)+2*len(w)+(2*k+3)*n)
                for (j, x), (t, _) in zip(z.layers, z.layers[1:]):
                    self.assertEqual(j+len(x), t)

    def test_parse(self):
        for k in (0, 1, 3):
            for w in words(5):
                for m in range(len(w)+1):
                    digits, plan = parse(k, m, tape(k, w))
                    self.assertEqual((digits, plan.pins), ("0"*(k*m)+w[:m], w[m:]))

    def test_invalid(self):
        for k, m, w in [(-1, 0, ""), (1, 1, "1"), (1, 1, "010"*12+"11"),
                        (1, 0, "010"*12+"0"), (0, 2, tape(0, "0"))]:
            with self.assertRaises(ValueError):
                parse(k, m, w)
        with self.assertRaises(ValueError):
            replay(0, "11", m=2)

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_clock(self):
        z = replay(1, "101")
        self.assertEqual(z.contacts, ((42, 913, "01"), (64, 14989, "01")))
        self.assertEqual((z.audit.singleton, z.audit.empty), (86, 88))
        self.assertEqual((z.tick, z.site, z.first), (28825, 280655, 911867))
        w = replay(0, "001")
        self.assertEqual((w.first, w.audit.phase), (None, 1))
        self.assertIsNotNone(replay(0, "001", flip=True).first)
        self.assertIsNone(replay(0, "000", flip=True).first)


if __name__ == "__main__":
    unittest.main()
