from itertools import product
from unittest import TestCase

from research.double_relay_bobbin_track.solo_fence_call.double_relay_bobbin_track_solo_fence_call import assemble, control, generated, replay
from research.general.orbits.orbits import sample


class Call(TestCase):
    def setUp(self):
        self.board = assemble("10101001", [(21, 20), (43, 34), (10, 65), (20, 128)])
        self.expected = [(55, 0), (160, 1), (294, 1), (564, 1)]

    def test_restart(self):
        self.assertEqual(replay(self.board), self.expected)
        for t, _ in self.expected:
            for start in range(t-4, t+2):
                self.assertEqual(replay(self.board, start=start),
                                 [p for p in self.expected if p[0]-3 >= start])

    def test_first_contact(self):
        for n, (t, b) in enumerate(self.expected):
            self.assertEqual(replay(self.board, flip=n), self.expected[:n]+[(t, 1-b)])

    def test_independent_orbits(self):
        for n in (None, 0, 1, 2, 3):
            v = self.board.visits[n if n is not None else -1]
            windows = [(t, 11, 6) for t in range(v.due+1)]
            _, rows = sample(self.board.row, windows, "python",
                             flip=None if n is None else (v.launch, v.site))
            column = "".join(row[0] for row in rows)
            self.assertEqual([(t, 1-int(rows[t][5])) for t in range(3, len(rows))
                              if column[t-3:t] == "000"], replay(self.board, flip=n))

    def test_generated(self):
        for word, tape, t, b in [("1", "01", 7143, 0), ("11", "101", 54503, 1)]:
            current, board = generated(word)
            self.assertEqual(current, tape)
            self.assertEqual(replay(board), [(t, b)])
            self.assertEqual(replay(board, flip=0), [(t, 1-b)])

    def test_small_margins(self):
        for span, k in product(range(1, 15), (7, 8, 9)):
            board = assemble("1011", [(span, k)]*3)
            self.assertEqual(len(replay(board)), 3)

    def test_domain(self):
        for stages in ([], [(0, 7)], [(1, 6)]):
            with self.assertRaises(ValueError):
                assemble("", stages)
        with self.assertRaises(ValueError):
            replay(self.board, flip=10)
        with self.assertRaises(ValueError):
            control(10, 7, (0, 1 << 10))
