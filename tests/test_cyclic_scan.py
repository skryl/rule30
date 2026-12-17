from itertools import product
import unittest

from research.cyclic.scan.cyclic_scan import (
    HI, LO, PACKETS, PIN, VERTICAL, capture, deadline, diagnostic, entry, first,
    fresh, labels, material, pairs, ray, replace, report, seed, verify,
)
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Row, words


class ScanTest(unittest.TestCase):
    def test_packets_and_unpacked_writes(self):
        for a, b in product("01", repeat=2):
            code = material(a+b, 0)
            # A cell-by-cell evolution of the pending record, independent of
            # the whole-row timing stripe and the optional packed simulator.
            row = Row(code, -14076, PACKETS[0][::-1], PACKETS[1])
            for i, slot in [(-665, a*3), (-1175, "00"+b)]:
                region = list(row.cone(i+12, i+14, 12))
                self.assertEqual(region[0], tuple(map(int, "111" if i == -665 else "010")))
                self.assertEqual(region[-1], tuple(map(int, slot)))
                self.assertEqual(material(a+b, 12)[i:i+3], slot)

    def test_slot_order_and_speed(self):
        for word in words(6):
            m = len(pairs(word))
            s = labels(word)
            self.assertEqual(len(s), 20*m)
            self.assertEqual(s.count("1"), m+10*word[::2].count("1"))
            self.assertEqual(deadline(m), report(m)+170)
            for i in range(m):
                self.assertLess(17*len(word), fresh(m))
                self.assertLess(fresh(m), first(m, i))
                self.assertEqual(ray(m, i)+first(m, i), -2)
                self.assertEqual(first(m, i) % 17, 12)
                self.assertLess(first(m, i)+516, entry(m, i, 0))

    def test_empty_full_unpacked_detector(self):
        z = verify("", backend="python")
        self.assertEqual(z.alarms()[0], 1224)
        self.assertIn(1266, z.temporal())
        x = seed("")
        scalar = ["".join(map(str, r)) for r in x.cone(LO, HI, len(z.frames)-1)]
        self.assertEqual(scalar, list(z.frames))

    @unittest.skipUnless(PIN.is_file(), "build hidden_tile_pin to test the timing stripe")
    def test_odd_and_even(self):
        # Both schedules see the very same four physical sites if phase
        # agrees. A final unpaired one instead selects 0011.
        for word in ("0", "1", "01", "11"):
            with self.subTest(word=word):
                z = verify(word)
                if "1" in word[::2]:
                    self.assertEqual(z.second(1, len(word) % 2), "0011" if len(word) == 1 else "1100")
                else:
                    self.assertIn(15521, z.alarms())
                    self.assertIn(15563, z.temporal())

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_arbitrary_pairs_and_detector(self):
        for word in words(4):
            with self.subTest(word=word):
                m = len(pairs(word))
                z = verify(word)
                self.assertEqual(z.heads(m), z.pending(m, fresh(m)))
                self.assertEqual(bool(z.alarms()), "1" not in word[::2])
                self.assertEqual(bool(z.temporal()), bool(z.alarms()))
        z = verify("01011011")
        self.assertEqual(z.pending(4, fresh(4)), "0000111100")
        self.assertEqual(z.second(4, 0), "11001100")

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_stationary_single_cell_intervention(self):
        for index in range(3):
            d, j, t, plain, switched = diagnostic("011", index)
            self.assertEqual((d, j+t), (80, 78))
            self.assertNotEqual(plain.cells(t+6, 4), switched.cells(t+6, 4))
            self.assertEqual(plain.cells(t+6, 6, 6), switched.cells(t+6, 6, 6))
        self.assertEqual((j, t), (-15013, 15091))
        self.assertEqual(plain.heads(2), "0011")
        self.assertEqual(plain.dates(2), [1525, 1531, 15091, 15097])
        self.assertEqual(plain.output(t, 1), "0011")
        self.assertEqual(switched.output(t, 1), "")

    @unittest.skipUnless(PIN.is_file() and EXE.is_file(), "build hidden_tile_pin and orbit_fast")
    def test_whole_record_changes_terminal(self):
        t, j, count, positive, _ = replace("011", 2, after=True)
        self.assertEqual((t, j, count), (15607, -12897, 1390))
        self.assertEqual(positive.alarms()[0], 29818)
        self.assertEqual("".join(positive.cells(t, -13) for t in range(29860, 29867)), VERTICAL)
        _, _, _, negative, _ = replace("0101", 2)
        self.assertEqual(negative.temporal(), [])
        self.assertEqual(negative.alarms(), [])
        # The alternate packet describes the low choice only.
        _, _, _, other, _ = replace("0101", 1)
        self.assertEqual(other.alarms()[0], 29818)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            seed("a")
        with self.assertRaises(ValueError):
            diagnostic("1", 1)
        with self.assertRaises(ValueError):
            replace("", 0)
        with self.assertRaises(ValueError):
            capture("", extra=-1)


if __name__ == "__main__":
    unittest.main()
