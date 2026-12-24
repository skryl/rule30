"""First returns, all seven width changes, and the reversible word machine."""

from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_epoch_switch_strip_head as head
from research.general.rule30.rule30 import words


class StripHeadTest(TestCase):
    def test_all_outcomes_and_restore(self):
        seen = set()
        for v in words(11):
            head.check(v)
            d, p = head.instruction(v)
            seen.add(d - 2 * p)
        self.assertEqual(seen, set(range(-4, 3)))

    def test_eighth_cell(self):
        for suffix in words(4):
            self.assertEqual(head.instruction("00010000" + suffix), (4, 3))
            self.assertEqual(head.instruction("00010001" + suffix), (4, 4))

    def test_full_row(self):
        for m, b in ((0, 1), (2, 0)):
            _, tick, pairs, length, counts = head.replay(m, b, "00101", 96)
            self.assertTrue(196 <= tick <= 388)
            self.assertEqual(length + 2 + 2 * pairs, 25 + 12 * m + 5 + tick)
            self.assertEqual(sum(counts.values()), 96)

    def test_generated_bit_steers_next_update(self):
        for efg in words(3):
            if len(efg) < 3:
                continue
            e, f, g = map(int, efg)
            for suffix in words(5):
                v = "10" + efg + suffix
                z = head.rewrite(v)
                signal = e or not (f or g)
                self.assertEqual(z[:3], "00" + str(int(signal)))
                self.assertEqual(head.restore(z), v)
                change = len(head.rewrite(z)) - len(z)
                if signal:
                    self.assertEqual(change, 1)
                elif f:
                    self.assertEqual(change, 0)
                else:
                    self.assertLess(change, 0)
