"""Independent checks of the permanent Bell record and all-tick contact."""
from itertools import product
import unittest

from research.compass_bell.overview.compass_bell import Target
from research.compass_bell.port import compass_bell_port as port
from research.general.orbits.orbits import EXE, sample
from research.general.rule30.rule30 import Program, words


class BellPortTest(unittest.TestCase):
    def test_program_record(self):
        for rules in product(words(1), repeat=2):
            for mark in range(2):
                p = Target(Program(rules), mark)
                for w in words(3):
                    data = port.tag(p, w)
                    self.assertEqual(port.unpack(data+"00110"), (p, w))
                    with self.assertRaises(ValueError):
                        port.unpack(data[:-1])

    def test_stable_sites_and_taps(self):
        for w in ("", "0", "1"):
            data = port.tag(port.TWO, w)
            board = port.build(data, 6)
            places = board.slots
            self.assertEqual(len(places), len(data)+1)
            self.assertEqual(places[-1], board.seed.start)
            for hi, lo in zip((-12,)+places, places):
                self.assertIn(hi-lo, (1, 2, 3))
            self.assertEqual("".join(str(board.seed[i]) for i in places), data+"1")
            self.assertFalse(set(places) & set(board.taps))
            self.assertTrue(all(board.seed[i] == 0 for i in board.taps))

    def test_independent_snapshots(self):
        p = Target(Program(("",)), 0)
        board = port.build(port.tag(p, "1"), 6)
        times = [0, 1, 31, 32, 79, 415, 416, 831, 832, 3117]
        _, rows = sample(board.seed, [(t, t+board.low, 12-board.low) for t in times])
        for t, strip in zip(times, rows, strict=True):
            self.assertEqual(port.decode(strip, board.low), (p, "1", t, board.period))

    def test_digit_and_pop(self):
        for rules in product(words(1), repeat=2):
            for mark in range(2):
                p = Target(Program(rules), mark)
                for j, w in product(range(4), words(4)):
                    t = port.date(p, j, w)
                    self.assertEqual(port.read(t), (j, w))
                    u = 32 << (6*j)
                    if not w:
                        self.assertEqual(t, 2*u)
                        continue
                    cost = port.price(p, j, w)
                    self.assertEqual(t+cost*u, port.date(p, j+1, w[1:]))
                    q = t//u % 26
                    self.assertIn(q, (13, 15, 17, 19))
                    self.assertLessEqual(q+cost, 26)
                    hits = [k for k in range(cost) if (q+k) % 13 == 0]
                    self.assertEqual(hits, [0] if p.armed(j) and w[0] == "1" else [])

    def test_empty_tape_suppresses_header(self):
        r = port.replay(word="", commands=1)
        self.assertEqual((r.ticks, r.contacts, r.first_ungated), (4033, (), 352))

    def test_silent_pop(self):
        r = port.replay(word="0", commands=1)
        self.assertEqual((r.openings, r.contacts), (((0, 0, "0"), (288, 1, "")), ()))

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for the full generated-bit replay")
    def test_generated_one(self):
        r = port.replay()
        self.assertNotEqual(r.backend, "python")
        self.assertEqual((r.ticks, r.rays), (258273, 54))
        self.assertEqual(r.openings, ((0, 0, "1"), (235744, 1, "1"), (258272, 2, "")))
        self.assertEqual(r.contacts, (235744,))
        self.assertEqual(r.first_ungated, 288)

    def test_numerical_limits(self):
        with self.assertRaises(ValueError):
            port.replay(commands=0)
        with self.assertRaises(ValueError):
            port.replay(budget=123)
        with self.assertRaises(ValueError):
            port.build("0", 2, ceiling=415)
        with self.assertRaises(ValueError):
            port.read(100)
        with self.assertRaises(ValueError):
            port.date(port.TWO, 0, "2")


if __name__ == "__main__":
    unittest.main()
