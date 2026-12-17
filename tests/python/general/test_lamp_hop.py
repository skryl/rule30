"""Three physical returns and independent mediation tests."""
import unittest
from dataclasses import replace

from research.general.lamp_hop import lamp_hop as hop


class TestLampHop(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.runs = hop.chain("python")

    def test_physical_dates(self):
        self.assertEqual([(p.relay, p.site, p.gate) for p in hop.TRIPS],
                         [(57, 53, 287), (666, 394, 2303), (4577, 2293, 14783)])
        for p in hop.TRIPS:
            self.assertGreater(p.site, p.start+2)
            hop.test_front(p)

    def test_unedited(self):
        actual = [next(v for v in values if not v.flips) for values in self.runs]
        self.assertEqual([v.next_start for v in actual], [297, 2313, 14785])
        self.assertEqual([v.received for v in actual], [1, 1, 1])
        self.assertEqual([v.returned for v in actual], [1, 1, 0])
        for left, right in zip(actual, actual[1:]):
            self.assertEqual(left.returned, right.launch)

    def test_each_setting(self):
        for trip, runs in zip(hop.TRIPS, self.runs):
            self.assertEqual([v.flips for v in runs], [
                ((trip.start, 5),), ((trip.start, 5), (trip.relay, trip.site)),
                ((trip.relay, trip.site),), ()])
            for v in runs:
                self.assertEqual(v.received, v.launch)
                self.assertEqual(v.returned, v.stored == trip.answer)
                self.assertEqual(v.next_start, trip.gate + (10 if v.returned else 2))

    def test_last_gate(self):
        self.assertEqual([v.returned for v in self.runs[-1]], [1, 0, 1, 0])
        self.assertEqual([v.next_start for v in self.runs[-1]], [14793, 14785]*2)

    def test_separate_trials(self):
        # The first alternate command gets back. Its new continuation
        # need not be accepted on the following original return date.
        self.assertEqual(hop.separate("python"), (5, None))

    def test_invalid(self):
        for trip in (replace(hop.TRIPS[0], start=10), replace(hop.TRIPS[0], distance=1),
                     replace(hop.TRIPS[0], answer=0)):
            with self.assertRaises(ValueError):
                hop.replay(trip, "python")


if __name__ == "__main__":
    unittest.main()
