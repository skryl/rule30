from unittest import TestCase

from research.copper.twill.copper_twill import TABLE, compact, display


class TestTwill(TestCase):
    def test_display(self):
        for pair in TABLE:
            for state, profile in ((0, 0), (0, 1), (1, 0)):
                _, data = display(pair, state, profile)
                self.assertEqual(data, [pair[state], str(1-state)])

    def test_short_scan(self):
        for word, mode, raw, diagnostic in (
            ("11", "prefix", ("01", "10"), ("10", "01")),
            ("01", "broadcast", ("01", "01"), ("10", "10")),
            ("0", "local", ("10",), ("01",)),
            ("1", "halt", ("00",), ("00",)),
        ):
            self.assertEqual(compact(word, mode)[1], raw)
            self.assertEqual(compact(word, mode, edit=True)[1], diagnostic)

    def test_guard(self):
        for word, mode in (("1", "prefix"), ("11", "broadcast")):
            with self.assertRaises(ValueError):
                compact(word, mode)
