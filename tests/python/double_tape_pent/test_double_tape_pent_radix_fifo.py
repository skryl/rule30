import unittest
from itertools import product

from research.double_tape_pent.radix_fifo.double_tape_pent_radix_fifo import PHASE, PERIOD, WRITE, replay, scan
from research.double_tape_pent.watch.double_tape_pent_watch import build
from research.double_tape_pent.radix_fifo.double_tape_pent_radix_fifo import program


class RadixFifoTest(unittest.TestCase):
    def test_all_source_pairs(self):
        for rule, word in product(PHASE, repeat=2):
            rec, = replay((rule,), word, 1)
            expected = word[1:] + (rule if word.startswith("1") else "")
            self.assertEqual(rec.written, word.ljust(2, "0"))
            self.assertEqual(rec.serial, rec.written)
            self.assertEqual(rec.packet, int(rec.serial, 2))
            self.assertEqual(rec.station, PHASE[expected])

    def test_both_pending_sites(self):
        for word, pin in product(("1", "01"), range(2)):
            rec, = replay(("01",), word, 1, edit=(0, pin))
            original = word.ljust(2, "0")
            expected = list(original)
            expected[pin] = str(1-int(expected[pin]))
            self.assertEqual(rec.tick, WRITE)
            self.assertEqual(rec.written, original)
            self.assertEqual(rec.serial, "".join(expected))
            self.assertEqual(rec.packet, int(rec.serial, 2))
            self.assertEqual(rec.station, (0, 4, 2, 3)[rec.packet])

    def test_alternating(self):
        plan = ("01", "")
        natural = replay(plan, "1", 4)
        self.assertEqual([r.serial for r in natural], ["10", "01"]*2)
        self.assertEqual([r.station for r in natural], [2, 4]*2)
        self.assertEqual(scan(plan, "1", 2), [])
        self.assertEqual(scan(plan, "01", 2), [2*PERIOD])
        self.assertEqual(scan(plan, "0", 2), [PERIOD, 2*PERIOD])
        self.assertEqual(scan(plan, "0", 2, edit=(0, 0)), [])

    def test_every_tick_after_edit(self):
        plan = ("01", "")
        for i in range(2):
            self.assertEqual(scan(plan, "1", 3, edit=(i, i)),
                             [PERIOD*n for n in range(i+1, 4)])

    def test_header(self):
        prog = program(("01", ""), 1)
        x, t = build(prog, PHASE[""])
        y, u = build(prog, PHASE["1"])
        self.assertEqual((t, x.start, len(x.data)), (u, y.start, len(y.data)))
        self.assertEqual([x.start+i for i, (a, b) in enumerate(zip(x.data, y.data))
                          if a != b], [-2])

    def test_input_checks(self):
        for rules, word in (((), "0"), (("00",), "0"), (("01",), "10")):
            with self.assertRaises(ValueError):
                replay(rules, word, 0)
        with self.assertRaises(ValueError):
            replay(("01",), "1", 0, edit=(0, 0))


if __name__ == "__main__":
    unittest.main()
