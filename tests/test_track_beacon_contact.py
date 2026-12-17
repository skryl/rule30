import unittest

from research.track.beacon_contact.track_beacon_contact import PIN, experiment, frames, install, select


class Contact(unittest.TestCase):
    def test_actual_slots(self):
        self.assertEqual(frames(), {".": "01", "X": "11", "Y": "00"})
        self.assertEqual(select(".YYXY"), "0100001100")

    @unittest.skipUnless(PIN.is_file(), "make hidden_tile_pin")
    def test_unequal(self):
        for data, expected in (("X", []), ("Y", [(12648, -1)])):
            self.assertEqual(experiment(data), (12651, select(data), expected))
        low, high = (install(select(s))[0] for s in "XY")
        self.assertEqual(low.start, high.start)
        self.assertEqual(low.data[:-234-2*828], high.data[:-234-2*828])
        self.assertEqual(low.data[-234:], high.data[-234:])

    @unittest.skipUnless(PIN.is_file(), "make hidden_tile_pin")
    def test_neutral(self):
        self.assertEqual(experiment(".YYXY"), (58143, "0100001100", [(58055, -8)]))

    @unittest.skipUnless(PIN.is_file(), "make hidden_tile_pin")
    def test_release(self):
        self.assertEqual(experiment("YX"), (24024, "0011", []))
        for edit in (2, 3):
            t, contacts, hits = experiment("YX", edit)
            self.assertIn((t-3, -1), hits)
            self.assertEqual(contacts[:edit+1], "0011"[:edit+1])


if __name__ == "__main__":
    unittest.main()
