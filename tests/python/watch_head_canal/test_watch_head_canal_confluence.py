import unittest
from itertools import product

from research.watch_head_canal.confluence import watch_head_canal_confluence as gate
from research.watch_head_canal.dyad.watch_head_canal_dyad import install as dyad


class ConfluenceTests(unittest.TestCase):
    def test_installation(self):
        for a, b in product((0, 1), repeat=2):
            row = gate.install(a, b)
            orig = dyad(a, b)
            self.assertEqual(row.data[:32], orig.data[:32])
            self.assertEqual(row.data[42:], orig.data[42:])
            self.assertEqual((row.left, row.right), (orig.left, orig.right))
            self.assertEqual((row[95], row[92]), (a, b))
            self.assertEqual(gate.edits(a, b, 0, 0, 0), ())
            self.assertEqual(gate.expected(a, b, 0, 0, 0), (1-a, 1-b, a & b))

    def test_controls(self):
        self.assertEqual(gate.taps(1, 0), (334, 1398, 421, 1485, 1481))
        self.assertEqual(gate.expected(1, 0, 0, 0, 0), (0, 1, 0))
        self.assertEqual(gate.expected(1, 0, 1, 0, 0), (1, 0, 0))
        self.assertEqual(gate.expected(1, 0, 1, 1, 0), (0, 0, 1))
        self.assertEqual(gate.expected(1, 0, 1, 1, 1), (0, 1, 0))
        with self.assertRaises(ValueError):
            gate.edits(0, 0, 2, 0, 0)

    @unittest.skipUnless(gate.EXE.is_file(), "make orbit_fast")
    def test_all_switches(self):
        gate.check_tail()
        for a, b, u in product((0, 1), repeat=3):
            contacts = set()
            for v, w in product((0, 1), repeat=2):
                job = a, b, u, v, w
                target = gate.expected(*job)
                for backend in ("auto", "scalar"):
                    self.assertEqual(gate.replay(*job, backend=backend)[1], target)
                contacts.add(target[:2])
            self.assertEqual(contacts, set(product((0, 1), repeat=2)))


if __name__ == "__main__":
    unittest.main()
