"""Independent replay of both source verdicts, counterfactuals and growing families."""

from itertools import product
import unittest

from research.bobbin.seam.bobbin_seam import (
    APPEND, BANK, DECISION, RESULT, Queue, age, bank, high_state, literal, trace,
)


class Seam(unittest.TestCase):
    def test_layout_and_bank(self):
        for a, b in product((0, 1), repeat=2):
            q = literal(a, b)
            self.assertEqual(len(q), 160)
            self.assertEqual((q[75], q[80]), (str(a), str(b)))
            self.assertEqual(q[:75] + "0" + q[76:80] + "0" + q[81:], literal(0, 0))
        for n, m in product(range(9), repeat=2):
            self.assertEqual(bank(n, m), high_state(BANK * (n + m) + RESULT))

    def test_births_and_decisions(self):
        origins = {
            (0, 0): ((86, 0), (94, 0), (1836, 4)),
            (0, 1): ((80, 0), (86, 0), (1864, 2)),
            (1, 0): ((75, 0), (86, 0), (1864, 2)),
            (1, 1): ((75, 0), (80, 0), (1899, 1)),
        }
        for (a, b), expected in origins.items():
            s = trace(a, b, 3000)
            t = 1166 + 80 * (a + b)
            self.assertEqual(s.queue[t].view(), bank(0, a + b))
            self.assertEqual(s.empty, 2159 if a != b else None)
            for j, d, pair in zip((235, 240, DECISION), (a | b, a & b, a ^ b), expected):
                i, k = pair
                self.assertEqual(s.origins[j], pair)
                self.assertEqual(s.child(i, k), j)
                self.assertEqual(int(s.queue[i + 1].bits[j - i - 1]), d)
                self.assertEqual(s.queue[j].bits[0], str(d))
                self.assertEqual(s.queue[j].phase, j % 5)
                self.assertEqual(APPEND[i % 5][k], str(d))
            for j in (235, DECISION):
                q = s.queue[j]
                changed = Queue(q.phase, str(1 - int(q.bits[0])) + q.bits[1:])
                self.assertEqual(bool(changed.after(2800).bits), bool(a ^ b))
            q = s.queue[DECISION]
            decisive = Queue(3, "1" + q.bits[1:])
            lag = (446, 246, 40)[a + b]
            self.assertTrue(decisive.after(lag - 1).bits)
            self.assertFalse(decisive.after(lag).bits)
            self.assertTrue(Queue(3, "0" + q.bits[1:]).after(800).bits)

    def test_only_two_edits(self):
        for a, b in ((0, 1), (1, 0), (1, 1)):
            q = trace(a, b, 235).queue[-1]
            for c, d in product((0, 1), repeat=2):
                changed = Queue(0, str(c) + q.bits[1:5] + str(d) + q.bits[6:])
                self.assertEqual(changed.view(), trace(c, d, 235).queue[-1].view())
                self.assertEqual(not changed.after(2600).bits, bool(c ^ d))

    def test_descendant_rows(self):
        for a in (0, 1):
            s = trace(a, a, 12000)
            path = s.rounds(a, 12)
            initial = (18, 2)[a]
            self.assertEqual(len(s.queue[path[0]].view().digits), initial)
            self.assertEqual(len(s.queue[-1].view().digits), (77, 53)[a])
            for n, i in enumerate(path):
                q = s.queue[i]
                self.assertEqual((q.bits[0], q.phase), ("1", 4))
                self.assertGreaterEqual(len(q.view().digits), initial + n)
                points = [s.branch(z, i) for z in path[:n]]
                self.assertEqual(len(set(points)), n)
                for j in points:
                    self.assertLessEqual(i, j)
                    self.assertEqual(q.bits[j - i], "1")
                    self.assertEqual(s.queue[j].phase, 1)
                    self.assertEqual(s.origins[j][1], 2)
                    self.assertEqual(s.child(j, 2) % 5, 1)
                if n == 12:
                    break
                j = i
                for k, phase in ((3, 2), (1, 0), (0, 4)):
                    t = s.child(j, k)
                    self.assertEqual(s.origins[t], (j, k))
                    self.assertEqual(s.queue[t].phase, phase)
                    self.assertGreaterEqual(t - j, initial + n)
                    j = t
                self.assertEqual(path[n + 1], j)

    def test_reader_intervals(self):
        for a, b in product((0, 1), repeat=2):
            s = trace(a, b, 2220)
            for i, (q, nxt) in enumerate(zip(s.queue, s.queue[1:])):
                gap = age(i + 1, nxt.bits) - age(i, q.bits)
                self.assertGreater(gap, 0)
                for k in range(len(APPEND[i % 5])):
                    rank = i + len(q.bits) + k + 1
                    self.assertEqual(gap > 1 << rank, q.bits[0] == "1")

    def test_rule30_ray(self):
        # Bit i denotes moving position -i. A common eastern half-line suffices.
        mask = (1 << 128) - 1

        def move(x):
            return (x ^ ((x << 1) | (x << 2))) & mask

        for pos in (0, 1, 5, 17, 51, 93):
            x = int("1d6329f7ccebf850" * 2, 16)
            y = x ^ (1 << pos)
            for _ in range(200):
                self.assertEqual((x ^ y) & ((1 << (pos + 1)) - 1), 1 << pos)
                x, y = move(x), move(y)


if __name__ == "__main__":
    unittest.main()
