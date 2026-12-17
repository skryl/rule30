import unittest
from itertools import product

from research.track.prism import track_prism as prism


class TestPrism(unittest.TestCase):
    def test_all_short_cones(self):
        for pattern in product("01", repeat=10):
            raw = "".join(pattern)
            gates = []
            x = list(map(int, pattern))
            for t in range(4):
                gates.extend((x[-2-t], x[-3-t]))
                strip = [0] + x + [0]
                x = [a ^ (b | c) for a, b, c in zip(strip, strip[1:], strip[2:])]
            for d in range(9):
                words = prism.check(raw, d)
                self.assertEqual(len(set(words)) == 3, not any(gates[:d]))

    def test_generated(self):
        run = prism.replay("1", ("0",), 550, "python", width=2)
        self.assertEqual(run.stop, (396, 366, 1))
        early, late, stop = run.trials
        self.assertEqual((early.head.bit, late.head.bit), (1, 0))
        self.assertEqual((early.label, late.label), (7, 5))
        self.assertEqual(late.trits, (3, 3, 2))
        self.assertEqual(stop.trits, (3, 1, 2))
        self.assertEqual(late.trits[0], stop.trits[0])
        self.assertIsNone(prism.replay("1", ("0",), 395, "python").stop)
        partial = prism.replay("1", ("0",), 396, "python")
        self.assertEqual(partial.stop, run.stop)
        self.assertIsNone(partial.trials[-1].centers)

    def test_tables(self):
        for tape in ("0", "1", "00", "01", "10", "11"):
            for rules in product(("", "0", "1", "10"), repeat=2):
                run = prism.replay(tape, rules, 640, "python")
                self.assertEqual(run.trials[0].head.bit, int(tape[0]))
        out = prism.replay("1", ("1",), 6000, "python")
        self.assertTrue(len(out.trials) >= 3)
        self.assertTrue(all(row.head.bit and not row.lamp.bit for row in out.trials))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            prism.check("101", 2)
        with self.assertRaises(ValueError):
            prism.replay("0", (), 12, "python")

    @unittest.skipUnless(prism.EXE.is_file(), "make orbit_fast")
    def test_native(self):
        for tape in ("01", "11"):
            avx = prism.replay(tape, ("0", "10"), 66000)
            cpu = prism.replay(tape, ("0", "10"), 66000, "scalar")
            self.assertEqual(avx.trials, cpu.trials)
            self.assertEqual(avx.trials[2].head.bit, int(tape == "01"))


if __name__ == "__main__":
    unittest.main()
