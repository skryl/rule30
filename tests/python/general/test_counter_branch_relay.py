from unittest import TestCase, skipUnless

from research.general.counter_branch import counter_branch_relay as relay
from research.general.orbits.orbits import EXE, sample


class CounterBranchRelayTest(TestCase):
    def test_literals_and_period(self):
        zero = relay.initial(0, 0, 0)
        self.assertEqual((zero.start, len(zero.data), len(zero.left), zero.right), (-134, 142, 498, "0"))
        for q, r, s in relay.INPUTS:
            row = relay.initial(q, r, s)
            self.assertEqual([row[i] for i in (-1, 0, 5)], [q, r, s])
            self.assertEqual([j for j in range(-134, 8) if row[j] != zero[j]],
                             [j for j in (-1, 0, 5) if row[j]])
            _, (before, after, again) = sample(row, [(0, -632, 498), (2, -1, 1), (6, -638, 498)], "python")
            self.assertEqual(before, again)
            self.assertEqual(after, str(q & r))
        with self.assertRaises(ValueError):
            relay.initial(0, 0, 2)

    @skipUnless(EXE.is_file(), "make orbit_fast for the full relay")
    def test_native(self):
        results = relay.table()
        self.assertEqual(len(results), 8)
        answers = "".join(first[134+relay.address(*key)[1]]
                          for key, (_, first, _) in results.items())
        self.assertEqual(answers, "00011011")
        self.assertEqual({first[134+22506:134+22508] for _, first, _ in results.values()},
                         {"00", "01", "10", "11"})

    @skipUnless(EXE.is_file(), "make orbit_fast for diagnostic flips")
    def test_interventions(self):
        for bits in relay.INPUTS:
            relay.diagnostic(*bits)
