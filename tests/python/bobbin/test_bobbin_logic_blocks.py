from itertools import product
import unittest

from research.bobbin.logic_blocks.bobbin_logic_blocks import (
    Queue, burst, direct, eight, load, menu, messages, snapshots, weave,
)


class BlockTests(unittest.TestCase):
    def test_independent_descendants_at_each_sweep(self):
        words = ((), (3,), (4,), (1, 3, 2), (3, 0, 4, 3))
        for write, h in product(range(5), range(1, 4)):
            cases = {}
            for u, v in product(words, repeat=2):
                a, b = (4, 3, 1), (2, 0, 3, 3)
                rows = tuple(snapshots(write, a, u, v, b, 5**h, h))
                self.assertEqual(rows[0], (write, a + u * 5**h, v * 5**h + b))
                cases[u, v] = rows
            for (u, v), rows in cases.items():
                for k, (p, left, right) in enumerate(rows):
                    self.assertEqual(p, cases[(), ()][k][0])
                    self.assertEqual(left, cases[u, ()][k][1])
                    self.assertEqual(right, cases[(), v][k][2])

    def test_one_copy_short_can_change_the_suffix(self):
        def end(count):
            return list(snapshots(0, (), (3,), (0,), (), count, 1))[-1]

        self.assertEqual(end(5), (0, (), (0,) * 5))
        self.assertEqual(end(4), (4, (), (4,) * 4))

    def test_full_trial_and_sharp_menu(self):
        for both in False, True:
            for h in (0, 1):
                seen = set()
                for (u, r), (v, _) in product(messages(1, both), messages(2, both)):
                    w = u * (5**h) + v * (5**h)
                    self.assertEqual(len(w), 24 * 5**h)
                    q = Queue(eight("10"), w)
                    q.run(8)
                    self.assertEqual(q.bits, w[8:] + r)
                    self.assertEqual(menu(u, r, w[8:]), direct(u + q.bits))
                    seen.add(r)
                self.assertEqual(len(seen), 4 if both else 2)

    def test_ordinary_letters_and_all_prefix_options(self):
        for n in range(5):
            rows = tuple(messages(n))
            self.assertEqual(len(rows), 2**n)
            self.assertEqual({w for w, _ in rows},
                             {weave(v) for v in product((0, 1), repeat=n)})
            for u, r in rows:
                tail = "00011101"
                for candidate, reply in rows:
                    self.assertEqual(menu(u, reply, tail) == direct(candidate + tail + r),
                                     candidate == u)

    def test_reachable_burst_and_marker(self):
        for n, m, payload in product((1, 2, 4), (0, 1, 9, 58, 125), ("1010", "01101")):
            (t, u), (s, v) = burst(payload, n, m)
            self.assertEqual((t % 8, s - t), (4, 8 * n))
            self.assertEqual(u, weave("1" * n + "0" * (m + 1) + "1"))
            self.assertEqual(v, weave("0" * (m + 1) + "1") + eight(payload)[5] * n)
            # The identity code and empty flanks. The condition Shift
            # admits every legal pop sequence and many additional ones.
            x, y = direct(u), direct(v)
            overhead = 8 * n + 8 + 8 + len(eight(payload)[5]) * n
            for k in range(m - overhead + 1):
                self.assertFalse(abs(len(x) - len(y)) <= k and x[k:] == y[:len(x)-k])

    def test_partial_sweeps_including_blanks(self):
        for write, group in product(range(5), ((), (3,), (1, 4), (4, 3, 1, 2, 3))):
            q = load(write, group, ())
            while q.cells and q.clock < 50:
                q.step()
                _, left, right = q.snapshot()
                u = left + right
                self.assertLessEqual(abs(len(u) - len(group)), q.highs)
                rest = group[q.highs:]
                self.assertEqual(rest, u[:len(rest)])


if __name__ == "__main__":
    unittest.main()
