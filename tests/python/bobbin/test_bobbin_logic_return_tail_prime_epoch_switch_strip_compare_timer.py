"""Autonomous zero-flag reload and a restored target at a comparison gate."""

from itertools import product
from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_timer as timer


class StripCompareTimerTest(TestCase):
    def test_independent_pins(self):
        base = timer.Timer(0, 0, 0, 0).word()
        self.assertEqual(len(base), 21)
        for j, pin in enumerate((1, 3, 9, 0)):
            word = timer.Timer(*(int(k == j) for k in range(4))).word()
            self.assertEqual([i for i, (a, b) in enumerate(zip(base, word)) if a != b], [pin])

    def test_all_states_and_reloads(self):
        for s, r, c, b in product((0, 1), repeat=4):
            first = timer.Timer(s, r, c, b)
            v = ("", "0010", "10101")[(s+r+c+b) % 3]
            _, visits, middle = timer.replay(first, v)
            self.assertEqual(len(middle), len(v) + 4*384)
            self.assertEqual(visits[-1], (1024, first))
            for (tick, u), (next_tick, w) in zip(visits, visits[1:]):
                self.assertEqual(next_tick-tick, 256)
                self.assertEqual(w.zero, int(u.zero == u.hold))
                if c:
                    self.assertEqual(w, first)
                else:
                    self.assertEqual(w.program, u.answer)
                    self.assertEqual(w.target, u.target ^ (1-u.answer))
                    self.assertEqual(2*w.program+w.zero, (2*u.program+u.zero+1) % 4)

    def test_changed_program_with_common_target(self):
        for r in (0, 1):
            for b in (0, 1):
                runs = [timer.replay(timer.Timer(s, r, 0, b), "101", 1)[1] for s in (0, 1)]
                self.assertEqual(runs[0][0][1].target, runs[1][0][1].target)
                self.assertNotEqual(runs[0][1][1].target, runs[1][1][1].target)
                self.assertNotEqual(runs[0][1][1].answer, runs[1][1][1].answer)

    def test_long_prefix_and_distinct_payloads(self):
        state = timer.Timer(1, 1, 0, 1)
        _, _, left = timer.replay(state, "00001", 16)
        _, _, right = timer.replay(state, "00101", 16)
        self.assertEqual(len(left), 6149)
        self.assertNotEqual(left, right)
