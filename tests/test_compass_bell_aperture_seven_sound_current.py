import unittest
from itertools import product

from research.compass_bell_seven_sound.current import compass_bell_aperture_seven_sound_current as current


class CurrentTests(unittest.TestCase):
    def test_all_masks(self):
        self.assertEqual(current.verify(), [(16, 5), (21, 12), (21, 12)])

    def test_marks(self):
        for contact, station, word in product((0, 1, 13), (0, 1), (0, 1)):
            self.assertEqual(current.replay(contact, station, True, (1 << 67) | word),
                             current.date(contact, station))

    def test_reversal(self):
        for word in (0, 0xDEADBEEF, (1 << 912)-1):
            self.assertEqual(current.replay(12, 0, True, word), 2521)
            self.assertIsNone(current.replay(12, 0, False, word))

    def test_silent_suffix(self):
        for suffix in (0, 1, 7, 0xABC123, (1 << 1001)-1):
            self.assertIsNone(current.replay(9, 1, False, suffix))

    def test_reset(self):
        for suffix in (0, 1, 7, 0xABC123, (1 << 1001)-1):
            self.assertIsNone(current.replay(9, 1, True, suffix, reset=True))

    def test_many_contacts(self):
        records = [r for prefix in product("01", repeat=3)
                   for r in current.contacts("".join(prefix), 3)]
        self.assertEqual({w[0] for w in records}, {518})
        self.assertEqual({w[2] for w in records}, {577, 647, 773, 1011})
        self.assertEqual({w[3] for w in records}, {"10000100000"})
        self.assertEqual(len({w[5] for w in records}), 32)
        self.assertEqual({w[5] % 13 for w in records}, {12})

    def test_invalid(self):
        with self.assertRaises(ValueError):
            current.replay(0, 0, True, -1)
        with self.assertRaises(ValueError):
            current.audit_case(True)
        with self.assertRaises(ValueError):
            current.date(-1, 0)


if __name__ == "__main__":
    unittest.main()
