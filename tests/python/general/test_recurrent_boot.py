from itertools import product
import unittest

from research.general.recurrent_boot import recurrent_boot as rb
from research.general.recurrent_range import recurrent_range as rr


class RecurrentBootTests(unittest.TestCase):
    def test_input(self):
        for a, b in product(range(2), repeat=2):
            row = rb.start(a, b)
            self.assertEqual((row.start, row.left, row.right), (-272, rr.LEFT, "0"))
            self.assertEqual(len(row.data), len(rr.DOCK)+11)
            self.assertEqual(tuple(row[i] for i in range(11)),
                             (1, 0, 0, 1, 1, 0, 1, 0, 0, a, b))
            self.assertEqual(list(row.cone(9, 9, 1))[-1], (a | b,))

    def test_generated(self):
        for a, b in product(range(2), repeat=2):
            visits = list(rb.replay(rb.start(a, b), 9))
            mode = 1-(a | b)
            for k, state in enumerate(visits):
                self.assertEqual((state.tick, state.origin), (97331+208*k, -44922-96*k))
                self.assertEqual(state.word & rr.MASK, rr.pattern(mode, 1-k % 2))
                self.assertEqual(state.bits, (mode, mode | (1-k % 2)))
            self.assertEqual(len({state.word >> rr.SIZE for state in visits[::2]}), 5)
            self.assertEqual(rb.compare(visits[0], visits[2]),
                             ((21668, 21837), (21644, 21644))[a][b])
            self.assertIsNone(rb.compare(visits[0], visits[0]))

    def test_candidate_or(self):
        # Changing the first OR on input 10 alters the data, but the
        # mode stays at zero. A truth-table match is insufficient.
        v = list(rb.replay(rb.start(1, 0), 3, flip_first=True))
        self.assertEqual([s.bits for s in v], [(0, 0), (0, 1), (0, 0)])
        self.assertNotEqual(v[0].word & rr.MASK, rr.SECOND)

    def test_validation(self):
        with self.assertRaises(ValueError):
            rb.start(2, 1)
        for args in ({"visits": 0}, {"width": 21599}):
            with self.assertRaises(ValueError):
                list(rb.replay(rb.start(0, 0), **args))
