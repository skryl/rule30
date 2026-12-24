"""Check programmed responses and insensitivity on missed dispatches."""

from itertools import product
import unittest

from research.bobbin.relay import bobbin_relay_rail_twin_gated_parity_sweep_gate as gate


class GateTests(unittest.TestCase):
    def test_circuit(self):
        for a, b, c in product(range(2), repeat=3):
            word = gate.symbol((a, b, c))
            self.assertEqual(gate.logic(word), (a | b, c ^ (a | b)))
            self.assertEqual(word[2], 0)
        self.assertEqual(gate.symbol(None)[2], 1)
        self.assertEqual(gate.logic(gate.symbol(None))[1], 0)

    def test_layout(self):
        for slots, (base, rank, configs) in gate.DEMO.items():
            taps = gate.bank.taps(rank+2)
            self.assertGreater(taps[rank], taps[2]+10*slots)
            self.assertEqual(base % (2 << rank), 0)
            for k, m, i, j in configs:
                self.assertEqual(155*k+189*m+696, base+2*i+j)
                self.assertLessEqual(j, 23*k+10+30*m)
            for menu in gate.MENUS:
                patch = gate.panel(slots, menu)
                change = patch ^ gate.bank.PLATE
                self.assertEqual((change & -change).bit_length()-1, taps[rank])
                self.assertLessEqual(change.bit_length(), taps[rank]+10*slots+1)

    def test_strike(self):
        first, second = gate.verify(1, 1)
        self.assertTrue(first.admitted)
        self.assertEqual(first.fields[0][:4], second.fields[0][:4])
        self.assertNotEqual(first.replies, second.replies)

    def test_miss(self):
        first, second = gate.verify(1, 3)
        self.assertFalse(first.admitted)
        self.assertEqual(first, second)


if __name__ == "__main__":
    unittest.main()
