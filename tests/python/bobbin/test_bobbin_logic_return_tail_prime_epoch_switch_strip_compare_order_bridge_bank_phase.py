"""One pin with no eastern receiver program."""

from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_phase as phase


class StripCompareOrderBridgeBankPhaseTest(TestCase):
    def test_pin(self):
        a, b = phase.row(0), phase.row(1)
        self.assertEqual([i for i in range(-84, 85) if a[i] != b[i]], [30])
        x = "".join(str(b[i]) for i in range(-56, 59))
        for backend in ("python", "auto"):
            _, data = phase.bank.sample(a, [(4, -60, 115)], backend)
            self.assertEqual(data[0], x)
        with self.assertRaises(ValueError):
            phase.row(2)

    def test_first_rank(self):
        direct = []
        for z in phase.play(1):
            self.assertEqual(z.target, 118)
            self.assertEqual(z.visit, 1083 if z.old == 0 else 1075)
            self.assertEqual((z.sign, z.flight.mask), (0, 0))
            self.assertEqual((z.flight.sent, z.flight.received), (z.pin, z.pin))
            self.assertEqual(z.flight.new, z.old ^ z.pin)
            windows = phase.rail.path(30, 118, z.visit)
            _, data = phase.bank.sample(phase.row(z.pin), windows, "python")
            f = phase.rail.read(30, 118, z.visit, data)
            self.assertEqual((f.sent, f.mask, f.old, f.new), (z.pin, 0, z.old, z.pin ^ z.old))
            direct.append((z.pin, z.old))
        self.assertEqual(set(direct), set(phase.rail.relay.PAIRS))

    def test_period(self):
        a = phase.play(1, 1084, backend="python")
        b = phase.play(1, 1100)
        for x, y in zip(a, b):
            self.assertEqual(y.visit, x.visit+16)
            self.assertEqual(x.flight, y.flight)
            self.assertGreaterEqual(x.visit, 1084+118)
            self.assertLess(x.visit, 1084+118+16)
