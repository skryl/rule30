import itertools
import unittest

from research.forward_loom_bobbin.cubic.forward_loom_bobbin_cubic import release
from research.forward_loom_bobbin.deadline.forward_loom_bobbin_deadline import replay, script
from research.forward_loom_bobbin.depth.forward_loom_bobbin_depth import literal
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import SOURCE, send
from research.forward_loom_bobbin.race.forward_loom_bobbin_race import pack


class DeadlineTests(unittest.TestCase):
    def test_every_even_sweep(self):
        for n, width in itertools.product(range(1, 14), (1, 4, 5)):
            u = tuple(map(int, release(n, width)))
            for _ in range(n):
                self.assertNotIn(4, u)
                q, escaped = send(4, u)
                self.assertEqual(q, 4)
                self.assertTrue(escaped)
                self.assertNotIn(3, escaped)
                q, v = send(0, u)
                self.assertEqual(q, 0)
                self.assertNotIn(4, v)
                q, u = send(0, v)
                self.assertEqual(q, 0)
            self.assertEqual(u, (3,)*width)

    def test_lists(self):
        for j in range(4):
            for xs in itertools.product(range(4), repeat=2):
                r = replay(j, xs)
                self.assertEqual(bool(r.survivors), max(xs) > j)
                self.assertLess(r.decision, r.last)
                self.assertLessEqual(r.last, r.command_bound)
        self.assertEqual(replay(0, []).last, 329)
        with self.assertRaises(ValueError):
            script(0, [-1])

    def test_examples(self):
        self.assertEqual(replay(5, [1, 5, 4])[:5], (794, 23841, 66785, 66794, 0))
        self.assertEqual(replay(5, [1, 6, 4])[:5], (914, 27441, 78220, 78279, 10))
        self.assertEqual(replay(2, [11]).survivors, 615)

    def test_raw_commands(self):
        for xs in ([0, 1], [0, 2]):
            w = pack(script(1, xs))
            rows = {t: u for t, u, _ in literal(w, 6)}
            for t, (_, tape) in enumerate(SOURCE.states(w, max(rows))):
                if t in rows:
                    self.assertEqual(tape, rows.pop(t))
            self.assertFalse(rows)
