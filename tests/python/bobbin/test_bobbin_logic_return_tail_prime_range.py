from unittest import TestCase

from research.bobbin.logic_return import bobbin_logic_return_tail_prime_range as panel


class PrimeRangeTest(TestCase):
    def test_profiles(self):
        panel.local()

    def test_schedule(self):
        compiler = panel._Compiler()
        panel.append_trigger(compiler)
        self.assertEqual(compiler.width, panel.TRIGGER_WIDTH)
        self.assertEqual(compiler.depth, panel.TRIGGER_TICKS)

    def test_twelve_counts(self):
        for i in range(12):
            for payload in ("", "0110000101001001"):
                with self.subTest(i=i, payload=payload):
                    _, count, marker, suffix = panel.replay(i, payload)
                    self.assertEqual((count, marker, suffix), (i, int(i == 0), payload))

    def test_reject_outside_guarantee(self):
        for i in (-1, 12):
            with self.assertRaises(ValueError):
                panel.replay(i)
        with self.assertRaises(ValueError):
            panel.replay(0, "01x")
