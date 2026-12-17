from itertools import product
import unittest

from research.bobbin.hinge.bobbin_hinge import (CASES, HIGH, PATHS, State, history, insert,
                         last_frame, neutral, patched, replay)
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import scan, send


class HingeTests(unittest.TestCase):
    def test_past_and_head_edits(self):
        for a, rounds in product((0, 1), (1, 2, 7)):
            w = last_frame(a, rounds)
            self.assertEqual(w, patched(a, a, rounds))
            y = patched(a, 1-a, rounds)
            self.assertEqual(len(w), len(y))
            self.assertEqual([j for j, (b, c) in enumerate(zip(w, y)) if b != c],
                             [HIGH[0]])
            self.assertEqual(w[HIGH[0]], str(a))
            z = last_frame(a, rounds, flip_low=True)
            self.assertEqual(z[HIGH[0]], str(1-a))
            # This earlier intervention changes other positions as well.
            self.assertNotEqual(z, y)
            for b in range(2):
                path, _ = history(a, b, rounds)
                self.assertEqual("".join(map(str, path)), PATHS[CASES.index((a, b))])

    def test_all_packets_and_all_four_cases(self):
        self.assertTrue(neutral())
        rows = list(replay())
        self.assertEqual([r.payload for r in rows], ["01234", "201", "334", "2410"])
        self.assertEqual([r.guide_period for r in rows], [15625, 3125, 15625, 625])
        self.assertEqual([r.before for r in rows], [3476585, 3422022, 3249671, 3952])
        self.assertEqual([r.after for r in rows], [0, 0, 0, 3308455])
        for words in (("", "", "", ""), ("14", "224411", "3312", "0")):
            self.assertEqual(tuple(r.payload for r in replay(2, words)), words)

    def test_middle_insertion(self):
        for p, left, right, target in product(
                range(5), ((), (2,), (2, 3)), ((), (1,), (3, 3)),
                (State(2, (0, 4, 1)), scan(0, ""), scan(0, "01000"))):
            word, n = insert(p, left, right, target)
            state = State(p, left+word+right)
            for _ in range(n):
                state = send(*state)
            self.assertEqual(state, target)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            last_frame(1, 0)
        with self.assertRaises(ValueError):
            patched(1, 2)
        with self.assertRaises(ValueError):
            list(replay(1, ("0", "1", "2")))
        with self.assertRaises(ValueError):
            list(replay(1, ("0", "1", "2", "5")))


if __name__ == "__main__":
    unittest.main()
