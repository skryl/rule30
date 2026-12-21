from itertools import product
from unittest import TestCase, skipUnless

from research.bobbin.relay import bobbin_relay_rail_twenty_three_prime_tally_cap as cap
from research.general.orbits.orbits import EXE


class PrimeTallyCap(TestCase):
    def test_layout(self):
        q = cap.station((("x", 1), ("y", 2)), 2)
        self.assertEqual(q.panel.cutoff, 1149406)
        self.assertEqual(len(q.pins), 16)
        self.assertEqual(len(set(q.panel.sites)), len(q.pins))
        for x, y in product((0, 1), repeat=2):
            row = q.row(dict(x=x, y=y))
            expected = [x if name == "x" else y for name in q.pins]
            self.assertEqual([row[z] for z in q.panel.sites], expected)

    def test_range(self):
        for threshold in (0, 1, 2, 7, 8, 50):
            panel = cap.station((("x & y", 3), ("x | ~y", 4)), threshold)
            self.assertGreater(panel.panel.cutoff, 0)
            self.assertEqual((panel.panel.cutoff-65470) % 672, 0)
        with self.assertRaises(ValueError):
            cap.station((), -1)
        with self.assertRaises(ValueError):
            cap.station((("x", -1),), 0)

    @skipUnless(EXE.is_file(), "compile orbit_fast to replay the stationary word")
    def test_multiple_arrival_times(self):
        q = cap.station((("x", 2),), 2)
        high = q.watch(dict(x=1))[1]
        low = q.watch(dict(x=0), extra=300)[1]
        self.assertEqual(high, q.panel.cutoff-48)
        self.assertEqual(low, high+2*168)

    @skipUnless(EXE.is_file() and cap.alarm.PIN.is_file(),
                "compile orbit_fast and hidden_tile_pin for the permanent guard")
    def test_guard(self):
        yes = cap.compile_terms((), 0)
        tick = yes.watch({})[1]
        self.assertEqual(tick, yes.panel.cutoff-48)
        self.assertEqual(yes.payload({}, tick)[1], tuple(f % 2 for f in range(16)))
        no = cap.compile_terms((), 1)
        self.assertIsNone(no.watch({}, extra=2048)[1])
        self.assertEqual(no.panel.blank.left, "01")
