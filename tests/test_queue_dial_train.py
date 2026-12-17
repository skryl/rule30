from itertools import product
import unittest

from research.queue_dial.train.queue_dial_train import check_source, gate, geometry, replay, schedule, tape


class DialTrainTest(unittest.TestCase):
    def test_all_short_sources(self):
        for n in range(10):
            for xs in map("".join, product("01", repeat=n)):
                result = check_source(xs)
                self.assertEqual(result.rank, 2*n+2)
                self.assertEqual(result.written, xs.count("1")+1)
                self.assertEqual(tape(xs, False), tape(xs, True)+"0")

    def test_symbolic_schedule(self):
        for xs in ("0"*289, "1"*289, "01"*152, "10"*156):
            d = check_source(xs)
            self.assertGreaterEqual(d.rank, 580)
            self.assertEqual(d.pin, 41*(d.contact+7)+6)
            self.assertEqual(d.report, 130*d.contact+935)
        self.assertNotEqual(schedule("01"*150).contact, schedule("10"*150).contact)
        with self.assertRaises(ValueError):
            schedule("011x")

    def test_placements(self):
        for u in range(568, 2000):
            t, pin, delay = geometry(u)
            self.assertEqual(t-u, pin)
            self.assertTrue(31 <= delay <= 1579)
        with self.assertRaises(ValueError):
            geometry(567)

    def test_all_residues(self):
        for i in range(13):
            replay(568+i)
        self.assertEqual(replay(569, "python"), "python")

    def test_fresh_east(self):
        for s in ("", "1", "011011"*180, "01"*301):
            gate(s)
            self.assertEqual(gate(s, "python"), "python")
