"""The flight is a causal XOR path, including on the isolated comparison."""

from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_rail as rail


class StripCompareOrderBridgeBankRailTest(TestCase):
    def test_common_path(self):
        seen = set()
        for q, r in rail.relay.PAIRS:
            case = rail.relay.inputs(q, r, counts=True)
            _, f = rail.one(case)
            self.assertEqual((f.launch, f.contact, f.mask), (3934, 3977, 1))
            self.assertEqual((f.sent, f.received, f.new), (1-q, q, 1-r))
            seen.add((f.sent, f.old))
        self.assertEqual(seen, set(rail.relay.PAIRS))

    def test_diagnostic(self):
        case = rail.relay.inputs(0, 1)
        _, f = rail.one(case)
        _, g = rail.one(case, flipped=True)
        self.assertEqual((g.old, g.mask), (f.old, f.mask))
        self.assertEqual((g.sent, g.received, g.new), (1-f.sent, 1-f.received, 1-f.new))
        self.assertEqual(f, rail.one(case, backend="python")[1])
        self.assertEqual(g, rail.one(case, backend="python", flipped=True)[1])

    def test_coordinates(self):
        path = rail.path(30, 118, 3977)
        self.assertEqual(path[0], (3934, 30-3934, 3))
        self.assertEqual(path[-2:], [(3977, 116-3977, 3), (3978, 118-3978, 1)])
        with self.assertRaises(ValueError):
            rail.path(30, 117, 3977)
