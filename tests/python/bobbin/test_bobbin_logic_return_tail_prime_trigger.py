from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_trigger as trigger


class PrimeTriggerTest(TestCase):
    def test_open_edge(self):
        trigger.local()

    def test_schedule(self):
        builder = trigger._Compiler()
        trigger.append_trigger(builder)
        self.assertEqual(builder.width, trigger.TRIGGER_WIDTH)
        self.assertEqual(builder.depth, trigger.TRIGGER_TICKS)

    def test_observed(self):
        for i in (*range(8), 13, 63):
            payload = "11011000000101100000010"
            _, count, carry, rest = trigger.replay(i, payload)
            self.assertEqual(count, min(i, 5))
            self.assertEqual(carry, int(i == 0))
            self.assertEqual(rest, payload)

    def test_reject(self):
        with self.assertRaises(ValueError):
            trigger.build(-1)
        with self.assertRaises(ValueError):
            trigger.build(0, "01x")
