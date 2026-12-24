"""Repeated nonlinear update, adjoining writable data and both moving ends."""

from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_rearm as rearm


class StripRearmTest(TestCase):
    def test_all_panels_and_both_end_bits(self):
        for x in range(64):
            p = rearm.Panel(*map(int, f"{x:06b}"))
            self.assertEqual(len(p.word()), 19)
            self.assertEqual(rearm.run_east(p.word(), 8)[3:7], p.collision())
            self.assertEqual(rearm.run_east(p.word(), 9)[3:5], f"{p.next().s}{p.d}")
            for b in (0, 1):
                self.assertEqual(rearm.run_east(str(b) + p.word(), 256),
                                 str(b ^ p.choice()) + p.next().word())

    def test_six_independent_sites(self):
        base = rearm.Panel(0, 0, 0, 0, 0, 0).word()
        for j, site in enumerate((15, 13, 2, 3, 1, 0)):
            variation = rearm.Panel(*(int(k == j) for k in range(6))).word()
            self.assertEqual([i for i, (a, b) in enumerate(zip(base, variation)) if a != b], [site])

    def test_complete_physical_orbits(self):
        for e in range(2):
            for d in range(2):
                p = rearm.Panel(e, d, d, 0, 1, 0)
                _, t, width, states = rearm.replay(p, "1010", 4, western=(d, e))
                self.assertEqual((t, width), (1024, 1540))
                self.assertEqual(states[0][0], states[-1][0])

    def test_carry_controls_the_end(self):
        p = rearm.Panel(1, 0, 1, 0, 0, 0)
        _, t, width, trace = rearm.replay(p, "", 8)
        self.assertEqual((t, width), (2048, 3072))
        for i, ((s, a), (_, b)) in enumerate(zip(trace, trace[1:])):
            self.assertEqual(2*s.w + s.s, i % 4)
            if i:
                self.assertEqual(int(b), int(a) ^ (1-s.w))
