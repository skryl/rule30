import unittest

from research.compass_queue.overview.compass_queue import encode
from research.general.rule30.rule30 import Program, words
from research.track_quorum.checkpoint.track_quorum_checkpoint import allocation, budget, physical


class CheckpointTests(unittest.TestCase):
    def test_real_branch(self):
        date, stop, live = physical()
        self.assertEqual((date, len(stop), len(live)), (16, 4, 4))
        self.assertIn("", stop)
        self.assertIn("01", live)
        p = Program(("1",))
        a = list(encode(p, "", "python").cone(0, 0, date))
        b = list(encode(p, "01", "python").cone(0, 0, date))
        self.assertEqual(a[:-1], b[:-1])
        self.assertNotEqual(a[-1], b[-1])

    def test_outcomes(self):
        p = Program(("1",))
        for w in words(3):
            states = list(p.states(w, 32))
            self.assertEqual(states[-1][1] == "", "1" not in w)
            self.assertTrue(all(t.count("1") == w.count("1") for _, t in states))

    def test_budget(self):
        trials, scarce, passing = budget()
        self.assertEqual(trials, 1024)
        self.assertGreater(scarce, 0)
        self.assertGreater(passing, 0)
        self.assertLessEqual(scarce + passing, trials)

    def test_too_few_copies(self):
        active = {0: 0, 1: 0, 2: 1, 3: 1}
        waiting = {10: 0, 11: 1}
        crowded, passed = allocation(active, waiting, 2, 2)
        self.assertFalse(crowded)
        self.assertEqual(passed, set(waiting))
        waiting[12] = 1
        self.assertEqual(allocation(active, waiting, 2, 2)[0], {1})

    def test_invalid(self):
        with self.assertRaises(ValueError):
            physical(8)
        with self.assertRaises(ValueError):
            allocation({1: 2}, {}, 2, 2)
        with self.assertRaises(ValueError):
            budget(2, 0)


if __name__ == "__main__":
    unittest.main()
