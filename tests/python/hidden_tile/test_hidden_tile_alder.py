"""A generated Queue mark and an independent late operand."""

import unittest

from research.hidden_tile.alder.hidden_tile_alder import ACTIVE, PERIOD, replay
from research.hidden_tile.balance.hidden_tile_balance import PIN


@unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin for long inverse strips")
class AlderTests(unittest.TestCase):
    def test_complete_table(self):
        # All eight triples. The western clocks depend on no evaluated comparisons.
        for n in range(8):
            with self.subTest(n=n):
                observed = replay(f"{n:03b}")
                self.assertEqual(observed.width, 114807)
                self.assertEqual(observed.reports, (4852,) if n % 4 in (1, 2) else ())

    def test_interventions(self):
        word = "110011101"
        initial = replay(word)
        self.assertEqual(initial.reports, (4852, 59750))
        self.assertEqual(initial.width, 334399)
        for kind in ("writer", "child", "late"):
            with self.subTest(contact=kind):
                observed = replay(word, changes=((1, kind),))
                self.assertEqual(observed.reports, (4852, 32301, 59750))
        both = replay(word, changes=((1, "child"), (1, "late")))
        self.assertEqual(both.reports, initial.reports)
        self.assertEqual(both.flips, ((PERIOD+790, 849), (PERIOD+ACTIVE, -2)))

    def test_terminal(self):
        self.assertEqual(replay("").reports, ())
        self.assertEqual(replay("11").reports, (4852,))


if __name__ == "__main__":
    unittest.main()
