import unittest

from research.cyclic.scan.cyclic_scan import PIN, VERTICAL, report
from research.cyclic.scan_contact.cyclic_scan_contact import HEADER, OFFSET, REST, SITE, WEST, contact, replay
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import words


class ContactTest(unittest.TestCase):
    def test_launch_geometry(self):
        self.assertEqual(len(REST), 234)
        self.assertEqual([i for i, (a, b) in enumerate(zip(REST, HEADER)) if a != b], [OFFSET])
        self.assertEqual((SITE, WEST, OFFSET), (149, 60, 89))
        for m in range(8):
            self.assertEqual(contact(m) % 17, 0)
            self.assertEqual(contact(m)+1020, report(m))

    def test_unpacked_empty(self):
        a = replay("", backend="python")
        self.assertEqual((a.tick, a.flag, a.edited), (204, "1", None))
        self.assertEqual(a.plain.alarms()[0], 1224)
        self.assertEqual(a.plain.temporal()[0], 1266)

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_one_cell_triggers(self):
        z = replay("011")
        self.assertEqual((z.tick, z.flag), (28798, "0"))
        self.assertEqual(z.plain.alarms(), [])
        self.assertEqual(z.plain.temporal(), [])
        self.assertEqual(z.edited.alarms()[0], 29818)
        self.assertEqual(z.edited.temporal()[0], 29860)
        self.assertEqual("".join(z.edited.cells(t, -13) for t in range(29860, 29867)), VERTICAL)
        # The intervention is strictly later than both stationary reads.
        for trace in (z.plain, z.edited):
            self.assertEqual(trace.dates(2), [1525, 1531, 15091, 15097])
            self.assertEqual(trace.heads(2), "0011")

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_first_match_both_branches(self):
        for word in [*words(3), "0101", "11111", "00110101"]:
            with self.subTest(word=word):
                z = replay(word)
                self.assertEqual(z.edited is None, "1" not in word[::2])
                a = z.edited or z.plain
                self.assertEqual(a.alarms()[0], z.tick+1020)
                self.assertEqual(a.temporal()[0], z.tick+1062)


if __name__ == "__main__":
    unittest.main()
