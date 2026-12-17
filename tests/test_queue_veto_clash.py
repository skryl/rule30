from itertools import product
import unittest

from research.queue_veto.clash.queue_veto_clash import check, records


class ClashTests(unittest.TestCase):
    def test_ordinary_source(self):
        for u, v in (("", ""), ("0", "0"), ("0", "1"), ("10", "01"), ("11", "11")):
            decision = check(u, v, all_commands=True)
            self.assertEqual(decision.empty is not None, u == v)
            self.assertEqual(decision.period, 200*sum(a != b for a, b in zip(u, v)))

    def test_launch_profiles(self):
        for n in range(3):
            words = ["".join(bits) for bits in product("01", repeat=n)]
            decisions = {(u, v): check(u, v) for u, v in product(words, repeat=2)}
            self.assertEqual(len({d.launch for d in decisions.values()}), 3**n)
            self.assertEqual(len({decisions[u, u].launch for u in words}), 2**n)

    def test_literal_controls(self):
        n = 3
        baseline = records("0"*n, "0"*n)
        used = set()
        for i in range(2*n):
            word = "0"*i+"1"+"0"*(2*n-i-1)
            data = records(word[:n], word[n:])
            self.assertEqual(len(data), len(baseline))
            changed = {j for j, b in enumerate(data) if b != baseline[j]}
            self.assertTrue(changed)
            self.assertTrue(changed.isdisjoint(used))
            used.update(changed)
