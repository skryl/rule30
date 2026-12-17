import unittest

from research.compass_bell_seven_sound.duo.compass_bell_aperture_seven_sound_duo import TAPES, contacts, payload, replay


class DuoTests(unittest.TestCase):
    def test_literals(self):
        for a, b in (("0", "1"), ("01", "11")):
            self.assertEqual(payload(a) ^ payload(b), 1 << 33)
        for a in ("0", "1"):
            self.assertEqual(payload(a) ^ payload(a+"1"), 1 << 26)
        for w in TAPES:
            self.assertEqual(payload(w).bit_length(), 39)
        with self.assertRaises(ValueError):
            payload("00")

    def test_contacts(self):
        self.assertEqual(contacts("0"), (("0", 0, 34, 0), ("", 6, 32, 1)))
        self.assertEqual(contacts("1"), (
            ("1", 0, 34, 1), ("0", 66, 93, 0), ("", 114, 133, 1)))
        self.assertEqual(contacts("01")[-1], ("1", 6, 33, 1))
        self.assertEqual(contacts("11")[-1], ("10", 514, 541, 1))

    def test_station(self):
        self.assertEqual(replay("0"), (14, 8, 207, None))
        self.assertEqual(replay("1"), (53, 17, 714, None))
        for w in ("01", "11"):
            hit = replay(w, horizon=2000)
            self.assertIsNone(hit.first_break)
            self.assertEqual(hit.lock, 52)

    def test_diagnostics(self):
        for w, edit, lock in (
            ("0", (6, 32), 156), ("1", (66, 93), 416), ("1", (114, 133), 520),
            ("1", (706, 5), 715), ("1", (706, 6), 715), ("1", (6, 32), 130),
        ):
            hit = replay(w, edit)
            self.assertIsNone(hit.first_break)
            self.assertEqual(hit.lock, lock)
        for edit in ((66, 93), (114, 133)):
            self.assertEqual(replay("0", edit), replay("0"))


if __name__ == "__main__":
    unittest.main()
