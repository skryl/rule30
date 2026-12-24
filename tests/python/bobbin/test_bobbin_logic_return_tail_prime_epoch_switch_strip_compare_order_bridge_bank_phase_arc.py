"""Bounded scheduling and ordinary first-launch checks."""

from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_phase_arc as arc


class StripCompareOrderBridgeBankPhaseArcTest(TestCase):
    def test_schedule(self):
        _, contact = arc.phase.prefix(0, 1, "python")
        # Recorded two-period trace on ray 214122. The standalone replay
        # remeasures this trace and the two complete long flights.
        word = "0000100001101111"
        t = 20+214123*16+47
        b, u = arc.choose(lambda v: contact(v)[2], lambda v: word[v % 16], t, 107002, 16)
        self.assertEqual((b, u), (3426035, 3426036))
        for q in (0, 1):
            v = 160+(b-160) % 16
            path = arc.rail.path(30, 118, v)
            _, data = arc.bank.sample(arc.phase.row(q), path)
            f = arc.rail.read(30, 118, v, data)
            self.assertEqual((f.received, f.old, f.new), (q, 1, 1-q))

    def test_all_lags(self):
        _, near = arc.phase.prefix(0, 1, "python")
        source = lambda t: near(t)[2]
        for word in ("0000100001101111", "0000000000000001", "1011000001010000"):
            pulse = lambda t: word[t % 16]
            for d in range(16):
                for t in range(200, 216):
                    b, u = arc.choose(source, pulse, t, d, 16)
                    self.assertTrue(t <= u < t+16)
                    self.assertTrue(u-4 <= b < u)
                    self.assertEqual(source(b), source(b+4))
                    self.assertNotEqual(pulse(u+d), pulse(u+d+4))
                    for v in range(b+1, u+1):
                        self.assertNotEqual(source(v), source(v+4))

    def test_invalid_departure(self):
        with self.assertRaises(ValueError):
            arc.play(435000, 435005)
