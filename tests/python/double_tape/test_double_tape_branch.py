import unittest
from itertools import product

from research.double_tape.branch import double_tape_branch as branch
from research.general.orbits.orbits import sample


class Branch(unittest.TestCase):
    def test_all_states(self):
        for a, b, s, w in product(range(4), range(4), range(2), range(2)):
            step, = branch.replay(b, 1, a=a, saved=s, probe=w, target=0)
            self.assertEqual(step.zero_before_b, b == 0)
            self.assertEqual(step.zero_after_a, a == 3)
            if s and a in (0, 1, 3):
                self.assertEqual(step.next_b, (b+{0: 1, 1: 0, 3: -1}[a]) % 4)

    def test_recurrence(self):
        for b in range(4):
            rows = branch.replay(b, 18)
            self.assertEqual([r.b for r in rows[:9]],
                             [b, (b-1) % 4, b, b, b, (2-b) % 4, b ^ 2, b ^ 2, b])
            self.assertEqual([rows[i].probe for i in (0, 8, 16)], [1, 0, 1])
            self.assertEqual([rows[i].target for i in (0, 1, 16, 17)], [1, 1, 0, 0])
            for i in (0, 1, 16, 17):
                self.assertEqual(rows[i].pulse, rows[i].target ^ (rows[i].b == 0))

    def test_independent_cone(self):
        left, right = (branch.machine(b, target=0) for b in (1, 3))
        self.assertEqual((left.start, left.left, left.right),
                         (right.start, right.left, right.right))
        self.assertEqual([left.start+i for i, (a, b) in enumerate(zip(left.data, right.data))
                          if a != b], [184])
        windows = [(3, 190, 1), (16160, 16160+184, 2), (16184, 16184+180, 3)]
        self.assertEqual(sample(left, windows, "python")[1], ["1", "00", "011"])
        self.assertEqual(sample(left, windows, "python", flip=(0, 184))[1],
                         ["1", "10", "010"])

    def test_fixed_target(self):
        pairs = branch.fixed(3)
        self.assertEqual([(a.source, b.source) for a, b in pairs], [(1, 0), (0, 1), (1, 0)])
        self.assertEqual([(a.target, b.target) for a, b in pairs], [(0, 0), (0, 1), (1, 1)])
        self.assertEqual([(a.result, b.result) for a, b in pairs], [(0, 1), (1, 1), (1, 0)])

    def test_reject_invalid_inputs(self):
        for b, args in [(4, {}), (0, {"a": -1}), (0, {"probe": 2})]:
            with self.assertRaises(ValueError):
                branch.machine(b, **args)


if __name__ == "__main__":
    unittest.main()
