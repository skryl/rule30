from itertools import product
from os import getenv
from unittest import TestCase, skipUnless

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch as switch


class CounterSwitchTest(TestCase):
    def test_literal_fields(self):
        for back in range(2):
            base = switch.row(back, 0)
            self.assertEqual((base.start, base.left, base.right), (-44, "0", switch.WIND))
            for bit in range(8):
                other = switch.row(back, 1 << bit)
                self.assertEqual(int(base.data, 2) ^ int(other.data, 2), 1 << (37+bit))

    def test_roles(self):
        for back, selector, left, right in product(range(2), range(2), range(4), range(4)):
            bits = selector | ((right & 1) << 1) | (left << 2) | ((right >> 1) << 4)
            tag, a, b, _, _ = switch.command(back, bits)
            if back:
                expected = (selector, (left-selector) % 4, (right-1+selector) % 4)
            else:
                expected = (1-selector, (left+1-selector) % 4, (right+selector) % 4)
            self.assertEqual((tag, a, b), expected)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            switch.row(0, -1)
        with self.assertRaises(ValueError):
            switch.row(2, 1)
        with self.assertRaises(ValueError):
            switch.replay(0, -1)

    @skipUnless(switch.EXE.is_file(), "build orbit_fast")
    def test_physical(self):
        for back in range(2):
            _, states, _ = switch.observations(back, 19, 1, "auto")
            self.assertEqual(switch.unpack(states[1]), switch.command(back, 19))

    @skipUnless(getenv("RULE30_PRIME_SWITCH") == "1", "set RULE30_PRIME_SWITCH for long replays")
    def test_all(self):
        self.assertEqual(switch.exhaustive()[1], 512)

    @skipUnless(getenv("RULE30_PRIME_SWITCH") == "1", "set RULE30_PRIME_SWITCH for long replays")
    def test_recurrent_work_bit(self):
        for bit, sign in ((0, 0), (0, 1), (1, 0)):
            _, slots, combinations = switch.replay(bit, direction=sign)
            self.assertEqual(slots, (7,))
            self.assertEqual(combinations, 8)
