import unittest

from research.penta.counter import penta_counter as pc


class CounterTests(unittest.TestCase):
    # Reach all instructions with distinct exits for both registers.
    PROGRAM = (("decX", 1, 2), ("incY", 0), ("decY", 3, 4), ("incX", 2), ("halt",))

    def test_alphabet(self):
        self.assertEqual(pc.alphabet(0), ())
        symbols = pc.alphabet(len(self.PROGRAM))
        allowed = set(symbols)
        self.assertEqual(len(symbols), 46 * len(self.PROGRAM))
        self.assertEqual(len(allowed), len(symbols))
        self.assertEqual(symbols[0], pc.Symbol("current", 0, False, "left"))
        self.assertEqual(symbols[21], pc.Symbol("current", 0, True, "v"))
        self.assertEqual(symbols[22], pc.Symbol("pending", 0, False, "left"))
        self.assertEqual(symbols[43], pc.Symbol("pending", 0, True, "v"))
        self.assertEqual(symbols[44], pc.Symbol("answer", 0, False, ""))
        self.assertEqual(symbols[45], pc.Symbol("answer", 0, True, ""))
        self.assertEqual(symbols[46], pc.Symbol("current", 1, False, "left"))
        for a in symbols:
            lo, hi = (pc.controller(self.PROGRAM, b, a) for b in (False, True))
            self.assertEqual(lo.wrap, hi.wrap)
            self.assertEqual(lo.last, hi.last)
            self.assertTrue(lo.ok or hi.ok)
            if lo.ok and hi.ok:
                self.assertFalse(lo.move)
                self.assertTrue(hi.move)
                self.assertFalse(lo.last)
            else:
                self.assertEqual(lo.move, hi.move)
                self.assertEqual(lo.output, hi.output)
            self.assertTrue(allowed.issuperset(lo.output + hi.output))

    def test_mirrored_input(self):
        self.assertEqual([pc.numeral(i) for i in range(5)],
                         ["L", "U", "V", "LVR", "ULVRLUR"])
        for n in range(11):
            f = pc.numeral(n)
            w = pc.encode(0, n, n)
            self.assertEqual(len(w), 4 * len(f) + 6)
            for r in (False, True):
                cells = tuple(a.cell for a in w if a.reg == r)
                self.assertEqual(cells, (*f, "left", "mid", "right", *f[::-1].lower()))

    def test_all_exits(self):
        for i, op in enumerate(self.PROGRAM):
            for x in range(9):
                for y in range(9):
                    w = pc.encode(i, x, y)
                    v = pc.cycle(self.PROGRAM, w)
                    if op[0] == "halt":
                        self.assertFalse(v)
                        continue
                    if op[0] in ("decX", "decY"):
                        r = op[0] == "decY"
                        selected, other = (y, x) if r else (x, y)
                        self.assertEqual(v, pc.stage(i, r, selected, other))
                        self.assertEqual(v[-1], pc.Symbol("answer", i, selected == 0, ""))
                        v = pc.cycle(self.PROGRAM, v)
                    self.assertEqual(v, pc.encode(*pc.step(self.PROGRAM, i, x, y)))

    def test_reuse_both_tests(self):
        for x, y in [(0, 0), (0, 3), (1, 0), (4, 2), (7, 1)]:
            result = list(pc.replay(self.PROGRAM, 0, x, y, 100))
            # Two transfers, first X into Y, then Y into X.
            self.assertEqual(result[-1], (3 * (2 * x + y) + 5, (4, x + y, 0), ()))
            self.assertTrue(all(w for _, _, w in result[:-1]))

    def test_sample_transfer(self):
        report = list(pc.replay(pc.TRANSFER, 0, 4, 1, 10))
        self.assertEqual(report[-1], (15, (2, 0, 5), ()))
        self.assertEqual([len(w) for _, _, w in report], [22, 14, 14, 10, 14, 14, 22, 22, 34, 34, 0])

    def test_no_erasure_on_loop(self):
        # Increment X. If X is positive, decrement it and enter the same loop.
        p = (("incX", 1), ("decX", 0, 2), ("halt",))
        result = list(pc.replay(p, 0, 4, 2, 500))
        self.assertEqual(result[-1], (750, (0, 4, 2), pc.encode(0, 4, 2)))
        self.assertTrue(all(w for _, _, w in result))

    def test_reject_invalid_scans(self):
        p = pc.TRANSFER
        initial = pc.encode(0, 0, 0)
        answer = pc.cycle(p, initial)[-1]
        with self.assertRaises(ValueError):
            pc.cycle(p, (answer,) + initial)
        with self.assertRaises(ValueError):
            pc.cycle(p, (initial[0],))
        with self.assertRaises(ValueError):
            pc.cycle(p, (initial[-1],) + initial)
        with self.assertRaises(ValueError):
            pc.cycle(p, (pc.Symbol("current", 0, False, "R"),) + initial)


if __name__ == "__main__":
    unittest.main()
