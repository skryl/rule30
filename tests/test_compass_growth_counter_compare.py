import unittest
from unittest.mock import patch

from research.compass_growth.counter_compare.compass_growth_counter_compare import State, pack, prepare, replay, schedule, unpack


class CompareTests(unittest.TestCase):
    def test_split_independent_transfer_both_directions(self):
        for active, other in (("X", "Y"), ("Y", "X")):
            table = (("dec"+active, 1, 0), ("inc"+other, 0))
            timings = []
            for amount in (1, 2):
                c = State(0, amount, 2-amount) if active == "X" else State(0, 2-amount, amount)
                pair = []
                for echo in (False, True):
                    word = pack(table, c, 1, True, echo)
                    self.assertEqual(unpack(word), (table, c, 1, True, echo))
                    with patch.object(State, "step", side_effect=AssertionError("consulted source")):
                        r = replay(word)
                    pair.append(r)
                    state = c
                    for visit in r.path:
                        self.assertEqual(visit.read.gate.state, state)
                        state = state.step(table)
                        self.assertEqual(visit.read.gate.target, state)
                    self.assertEqual(bool(r.decision.bit), amount == 1)
                    self.assertEqual(r.decision.target.pc, int(amount != 1))
                    self.assertNotEqual(r.alternate.pc, r.decision.target.pc)
                    self.assertEqual(r.observed, r.timing.echo if echo else r.timing.direct)
                    self.assertEqual(r.gate_site == 0, not echo)
                    self.assertEqual(r.gate_site+r.observed, r.timing.direct)
                    self.assertLess(r.observed, r.next_tick)
                    self.assertEqual(r.after[0], str(int(amount == 1)))
                    self.assertNotIn(r.timing.guard, r.trace[:-1])
                    self.assertEqual(r.trace[-1] == r.timing.guard, amount == 1)
                direct, delayed = pair
                self.assertEqual(direct.after, delayed.after)
                self.assertEqual(direct.before, delayed.before)
                self.assertEqual(direct.trace, delayed.trace)
                timings.append((direct.timing, direct.path[1].tick))
            self.assertEqual(timings[0][0], timings[1][0])
            self.assertNotEqual(timings[0][1], timings[1][1])

    def test_drain_reaches_halt_or_returns_to_the_loop(self):
        table = (("decX", 0, 1), ("halt",))
        a = replay(pack(table, State(0, 2, 1), 2, False, False))
        b = replay(pack(table, State(0, 3, 0), 2, False, False))
        self.assertEqual(a.timing, b.timing)
        self.assertEqual(a.shift, b.shift)
        self.assertEqual(a.before[:3], "011")
        self.assertEqual(b.before[:3], "000")
        self.assertEqual(a.decision.target, State(1, 0, 1))
        self.assertEqual(a.alternate, State(0, 0, 1))
        self.assertEqual(b.decision.target, State(0, 0, 0))
        self.assertEqual(b.alternate, State(1, 1, 0))
        self.assertEqual(a.timing.depth, 43)

    def test_positive_longer_prefix_and_zero_bound(self):
        table = (("decX", 0, 0),)
        r = replay(pack(table, State(0, 3, 0), 3, False, False))
        self.assertEqual([v.read.gate.bit for v in r.path], [0, 0, 0, 1])
        self.assertEqual(r.timing, schedule(table, 0, 3, 3, False))
        self.assertEqual(r.trace[-1], r.timing.guard)

    def test_reject_invalid_schedules(self):
        table = (("decX", 0, 1), ("halt",))
        c = State(0, 1, 0)
        for word in ("", "11", "001", "01011", "x", pack(table, c, 0, False, False),
                     pack(table, c, 2, False, False), pack(table, c, 1, True, False),
                     pack(table, State(0, 4, 1), 1, False, False)):
            with self.assertRaises(ValueError):
                prepare(word)


if __name__ == "__main__":
    unittest.main()
