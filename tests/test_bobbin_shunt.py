import unittest
from itertools import product

from research.bobbin.shunt.bobbin_shunt import (PHASES, WIDTH, X, Z, frame, observe, page, run, seed)
from research.bobbin.weft.bobbin_weft import advance


class ShuntTests(unittest.TestCase):
    def test_independent_slots(self):
        # Every raw input bit is a literal, complemented literal or constant.
        columns = set(zip(*(frame(0, c, True) for c in range(4))))
        self.assertEqual(columns, set(map(tuple, ("0000", "1111", "0011", "1100",
                                                   "0101", "1010"))))
        tape = seed("00011011")
        self.assertEqual(len(tape), 45520*4+7659)
        self.assertEqual(advance(0, tape, len(tape)), page(1, (0, 1, 2, 3)))

    def test_all_cases_and_edits(self):
        for n, c in product(range(4), repeat=2):
            bank = (c,)
            i = (n+1) % 4
            tape = page(i, bank)
            self.assertEqual(len(tape), WIDTH+(7659, 7698, 7673, 7600)[i])
            rows = [observe(bank, n, PHASES[i], tape, 0, v)[0] for v in range(4)]
            self.assertEqual(len({(r.high.writer, r.high.word) for r in rows}), 1)
            self.assertEqual(len({(r.low.writer, r.low.word) for r in rows}), 1)
            self.assertEqual([r.high.issued for r in rows], [X, "0", "0", Z])
            self.assertEqual([r.next_values[0] for r in rows], [1, 2, 3, 0])
            r = rows[(c+n) % 4]
            self.assertEqual(r.next_width_change, 0)
            self.assertEqual(r.operands, (r.selected,))

    def test_shared_producer(self):
        a = list(run("01", 3, 5))
        b = list(run("10", 3, 5))
        for u, v in zip(a[::4], b[::4]):
            self.assertEqual((u.operands, v.operands), ((0,), (1,)))
            self.assertEqual(u.high.writer, v.high.writer)
            self.assertEqual(u.high.word, X)
            self.assertEqual(v.high.word, X)
            self.assertEqual(u.high.received+1, v.high.received)
            self.assertEqual((u.high.issued, v.high.issued), (X, "0"))
            self.assertEqual((u.next_values, v.next_values), ((1,), (2,)))
        self.assertEqual(a[-1].start-a[0].start, 4*WIDTH+30630)

    def test_single_bit_fanout(self):
        bank = (1, 0, 3, 2, 0, 2, 0)
        for n in range(8):
            i = (n+1) % 4
            tape = page(i, bank)
            t = PHASES[i]
            x, w = observe(bank, n, t, tape, index=1)
            y, z = observe(bank, n, t, tape, index=1, replacement=(x.selected ^ 1))
            self.assertEqual(y.operands, x.operands)
            self.assertEqual(y.next_values[0], x.next_values[0])
            for j in (1, 3, 4, 5, 6):
                self.assertEqual(y.next_values[j], x.next_values[j] ^ 3)
            self.assertNotEqual(len(w) % 5, len(z) % 5)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            seed("100")
        with self.assertRaises(ValueError):
            list(run("00", 1, 1, 1))
        with self.assertRaises(ValueError):
            observe((0,), 0, 4, page(1, (0,)), replacement=4)


if __name__ == "__main__":
    unittest.main()
