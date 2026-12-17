import unittest

from research.two_feedback.coupled.two_feedback_coupled import State, advance, replay, seed, verify
from research.two_feedback.quad.two_feedback_quad_board import replay as packet_replay


class CoupledTest(unittest.TestCase):
    def test_natural_inputs_and_excess_y(self):
        for x, y in ((0, 0), (0, 4), (3, 1), (2, 5), (4, 4), (6, 2)):
            for charged in (0, 1):
                with self.subTest(x=x, y=y, charged=charged):
                    row = seed(x, y, charged)
                    observed = replay(row)
                    verify(observed)
                    initial = State("charged" if charged else "openX", x+2*charged, y)
                    self.assertEqual(observed.launches[0].state, initial)
                    if not charged:
                        self.assertEqual(bool(observed.hits), x >= y and (x-y) % 4 == 0)

    def test_credit_is_an_actual_later_x_decision(self):
        for x in (4, 6):
            row = seed(x, 2)
            baseline = replay(row)
            for n in range(x):
                changed = replay(row, n)
                verify(changed, n)
                self.assertNotEqual(bool(baseline.hits), bool(changed.hits))
                self.assertEqual(changed.launches[:n+1], baseline.launches[:n+1])
                for a, b in zip(baseline.launches[n+1:], changed.launches[n+1:]):
                    self.assertEqual((a.tick, a.site, a.state.y), (b.tick, b.site, b.state.y))
                    self.assertEqual(abs(a.state.x-b.state.x), 2)
                    self.assertNotEqual(a.state.pc, b.state.pc)
                self.assertNotEqual(changed.launches[-1].x_zero, baseline.launches[-1].x_zero)
                self.assertEqual(changed.launches[-1].y_zero, baseline.launches[-1].y_zero)

    def test_four_passes_and_eighteen_instructions(self):
        obs = replay(seed(9, 1))
        verify(obs)
        for start in (1, 5):
            visits = obs.launches[start:start+5]
            steps = [len(advance(v.state)) for v in visits[:4]]
            self.assertEqual(steps, [5, 6, 5, 2])
            self.assertEqual([v.state.y for v in visits], [0, 1, 0, 1, 0])
            self.assertEqual([b.state.x-a.state.x for a, b in zip(visits, visits[1:])],
                             [1, -1, -3, -1])

    def test_packet_compatibility(self):
        row = seed(5, 1)
        for edit in (None, 0, 3):
            packet = packet_replay(row, edit)
            obs = replay(row, edit)
            self.assertEqual(obs.hits, packet.hits)
            self.assertEqual(tuple(v.grant for v in obs.launches[:-1]), packet.flags)
            for i, (v, l) in enumerate(zip(obs.launches, packet.register)):
                self.assertEqual(v.state.x, 5-i+(l & 2))
                self.assertEqual(v.state.y, max(1-i, 0)+(l & 1))

    def test_inactive_edit(self):
        with self.assertRaises(ValueError):
            replay(seed(1, 1), 1)
        with self.assertRaises(ValueError):
            replay(seed(0, 2), 0)
