"""Two essential operands at the same higher physical gate."""

from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_compare_order_bridge_bank_relay as relay
from research.general.orbits.orbits import EXE


class StripCompareOrderBridgeBankRelayTest(TestCase):
    def test_reference(self):
        self.assertEqual(relay.find_gate(), (214124, 0x0F61, 430490))
        self.assertEqual(relay.program(105)[:4], (214124, 430601, 14, (1, 0, 0, 0)))
        self.assertEqual(relay.program(3978)[:4], (214124, 434474, 19, (0, 1, 1, 0)))

    def test_selection(self):
        for t in range(16):
            _, _, offset, f, signals = relay.program(t)
            self.assertLess(offset, 20)
            self.assertNotEqual(f[:2], f[2:])
            self.assertNotEqual(f[::2], f[1::2])
            self.assertEqual(len(set(signals.values())), 4)

    @skipUnless(EXE.is_file(), "build orbit_fast for the 430,000-tick light cones")
    def test_two_writes(self):
        seen = set()
        for q, r in relay.PAIRS:
            case = relay.inputs(q, r, counts=True)
            _, load, (a, b), u, decision, old, new = relay.replay(case, q, r)
            self.assertEqual((load, u), (3978, 434493))
            self.assertEqual((a, b), (q, 1-r))
            self.assertEqual((decision, old, new), (a ^ b, 1-q, r))
            seen.add((a, b))
        self.assertEqual(seen, set(relay.PAIRS))

    @skipUnless(EXE.is_file(), "build orbit_fast to replay the third register")
    def test_direct(self):
        case = relay.inputs(0, 0)
        self.assertEqual(relay.replay(case, 0, 0, chain=False)[1:],
                         (105, (0, 0), 430615, 1, 1, 0))
