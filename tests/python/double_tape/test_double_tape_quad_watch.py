import itertools
import unittest

from research.double_tape.quad.double_tape_quad import install
from research.double_tape.quad_watch.double_tape_quad_watch import IDENTITY, Test, marked, prepare, replay, rising, scan, signature, triple


class QuadWatchTest(unittest.TestCase):
    def test_all_map_probe_combinations(self):
        for action in itertools.product(IDENTITY, repeat=4):
            for enabled, target in itertools.product((False, True), IDENTITY):
                before, arm, after = triple(Test(enabled, target, action))
                self.assertNotEqual(before, IDENTITY)
                self.assertNotEqual(after, IDENTITY)
                self.assertEqual(arm == IDENTITY, enabled)
                for q in IDENTITY:
                    self.assertEqual(before[q] == 0, target == q)
                    self.assertEqual(after[arm[before[q]]], action[q])

    def test_repeated_without_stopping(self):
        p = [Test(True, 0, (1, 2, 3, 0))]*5
        lower = prepare(p)
        a, b = install(lower, 0), install(lower, 3)
        self.assertEqual([i+a.start for i, (x, y) in enumerate(zip(a.data, b.data)) if x != y], [-2])
        self.assertEqual(scan(a, 49950, signature("auto"))[0], (3330, 43290))
        self.assertEqual(scan(b, 49950, signature("auto"))[0], (13320,))

    def test_coalescence_and_disable(self):
        p = (Test(True, 3, (2, 2, 2, 2)), Test(False, 2, (1, 0, 3, 2)),
             Test(True, 3, (0, 1, 3, 2)))
        alarms, states = replay(p, 3)
        self.assertEqual(alarms, (3330, 23310))
        self.assertEqual(states, (3, 2, 3, 2))

    def test_transition_filter(self):
        f = (1, 0, 3, 2)
        self.assertEqual(rising(f, lambda x: x % 2), marked(f, 5))
        self.assertEqual(replay(marked(f, 5), 2)[0], (23310,))
        self.assertEqual(replay(marked(f, 5), 3)[0], ())


if __name__ == "__main__":
    unittest.main()
