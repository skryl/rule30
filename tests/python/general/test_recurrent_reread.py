from itertools import product
import unittest

from research.general.reread.recurrent_reread import reread


class ReceiverTests(unittest.TestCase):
    def test_programmed(self):
        for a, storage, gate in product((0, 1), repeat=3):
            r = reread(("101",), a, 1, storage=storage, gate=gate)
            v = 1 ^ a ^ storage
            self.assertEqual(r.stored.bit, v)
            self.assertEqual(r.inputs, (1, 0, v ^ 1))
            self.assertEqual((r.first.bit, r.second.bit), (v ^ gate, v ^ gate))
            self.assertEqual(r.first.tick-r.stored.tick, 1411)
            self.assertEqual(r.second.tick-r.first.tick, 416)
            self.assertEqual(r.second.site-r.first.site, -192)

    def test_fresh(self):
        for index, a, storage, gate in product(range(4), (0, 1), (0, 1), (0, 1)):
            r = reread((), a, 1, index, storage, gate)
            v = a ^ (index % 2) ^ storage
            triple = (v ^ 1, 1, 1) if index % 2 else (1, v ^ 1, 0)
            self.assertEqual(r.stored.bit, v)
            self.assertEqual(r.inputs, triple)
            self.assertEqual((r.first.bit, r.second.bit), (v ^ gate, v ^ gate))

    def test_bad_calls(self):
        with self.assertRaises(ValueError):
            reread((), 1, 1)
        with self.assertRaises(ValueError):
            reread((), 1, 1, -1)


if __name__ == "__main__":
    unittest.main()
