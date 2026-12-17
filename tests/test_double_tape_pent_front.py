import unittest
from itertools import product

from research.double_tape_pent.front.double_tape_pent_front import Cell, Train, of_gaps, replay, table
from research.double_tape.remote.double_tape_remote import patch


class FrontTest(unittest.TestCase):
    def test_all_labels_and_command_edits(self):
        for g in (4, 73, 258):
            a, b = Train((Cell(g),)), Train((Cell(g, 0),))
            for s in range(5):
                normal, (u,) = replay(a, s, left="101", right="0111")
                edited, (v,) = replay(a, s, edits={0})
                self.assertEqual(normal, a.evaluate(s))
                self.assertEqual(edited, b.evaluate(s))
                self.assertNotEqual(normal, edited)
                self.assertEqual((u.tick, u.site), next(a.contacts()))
                self.assertEqual(u.written, v.written)

    def test_balanced_triples(self):
        for n in (0, 12):
            ops = [Train(of_gaps(n, (r, 0, 2-r))) for r in range(3)]
            self.assertEqual({p.period for p in ops}, {7088+44*n})
            for s in range(5):
                for p in ops:
                    self.assertEqual(replay(p, s)[0], p.evaluate(s))

    def test_every_stationary_map(self):
        for f in product(range(5), repeat=5):
            p = table(f)
            self.assertEqual(p.period, 41126)
            self.assertTrue(all(c.digit == 1 for c in p.cells))
            self.assertEqual(tuple(p.evaluate(s) for s in range(5)), f)
        p = table((1, 2, 3, 4, 0))
        for s in range(5):
            self.assertEqual(replay(p, s)[0], (s+1) % 5)

    def test_edited_receiver(self):
        p = Train([Cell(4)])
        board = patch([p], 1)
        location = next(p.contacts(station=board.station))
        self.assertTrue(board.result())
        self.assertFalse(board.result(flip=location))
        self.assertEqual(board.date, 1302744)

    def test_invalid(self):
        for g in (0, 2, 3, 7, -4):
            with self.assertRaises(ValueError):
                Cell(g)
        with self.assertRaises(ValueError):
            Cell(4, 2)
        with self.assertRaises(ValueError):
            table((0, 1, 2, 3))


if __name__ == "__main__":
    unittest.main()
