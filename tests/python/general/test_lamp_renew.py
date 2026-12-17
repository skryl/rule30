"""Delayed overwrites, all switches, and lower bounds for stationary tests."""
import unittest

from research.general.lamp_renew import lamp_renew as renew


class TestLampRenew(unittest.TestCase):
    def test_no_assistance(self):
        for x in (0, 3, 11, 19, renew.SHARP, (1 << 70) + 27):
            events = renew.replay(x, 312, "python")
            self.assertLess(events.writes[0], 1216)
            self.assertLess(events.changes[0], 1200)
            self.assertLessEqual(max(b-a for a, b in zip(events.writes, events.writes[1:])), 1216)
            self.assertLessEqual(max(b-a for a, b in zip(events.changes, events.changes[1:])), 1200)
            self.assertEqual(set(events.transfers) & set(events.changes), set(events.writes))

    def test_tables(self):
        write, switch = renew.build_tables()
        self.assertEqual(write, renew.OVERWRITE)
        self.assertEqual(write.bit_count(), 197)
        self.assertEqual(switch.bit_count(), 974)
        for x in range(4096):
            if x & 7 not in (0, 3, 7):
                continue
            high = x & 15 == 11
            expected = renew.switches(x)
            row = "11010101" + f"{x:012b}"[::-1]
            self.assertEqual(renew.write(row), expected and high)
            self.assertEqual(renew.change(row), expected)
            self.assertEqual(renew.change(row, True), expected)
            for suffix in (1, 3, 0xBA47):
                self.assertEqual(renew.switches(x | (suffix << 12)), expected)

    def test_strip_and_sharpness(self):
        self.assertEqual(renew.pool(), [256, 44, 61, 53, 42, 34, 21, 13])
        self.assertEqual(renew.example("python"), (
            "11011", "11010", "11111", "11010", "11111", "11111", "11111", "11010", "11001"))
        events = renew.replay(renew.SHARP, 10, "python")
        self.assertEqual(events.transfers, (0, 8, 24, 56))
        self.assertEqual(events.writes, (56,))
        self.assertEqual(events.changes, (56,))

    def test_individual_sites(self):
        # Each listed active input changes status when exactly the tested site is reversed.
        for sensor, words in (
            (renew.write, [11, 11, 107, 91, 59, 27, 507, 43, 11, 11]),
            (renew.change, [27, 11, 15, 15, 59, 27, 15, 15, 11, 11]),
        ):
            for k, x in enumerate(words, 2):
                u, v = (renew.samples(y, 0, "python")[0] for y in (x, x ^ (1 << k)))
                self.assertTrue(sensor(u))
                self.assertFalse(sensor(v))
                self.assertEqual([i-7 for i, (a, b) in enumerate(zip(u, v)) if a != b], [k+1])

    def test_clock_and_register(self):
        # Active input pairs used by the two lower bounds.
        for sensor, positive, other, tick in (
            (renew.write, 61787, 243, 8),
            (renew.change, 5091, 19, 8),
        ):
            u = renew.samples(positive, 0, "python")[0]
            v = renew.samples(other, tick, "python")[tick]
            self.assertNotEqual(sensor(u), sensor(v))
            self.assertEqual([i-7 for i, (a, b) in enumerate(zip(u, v)) if a != b], [1, 2])
        for x, y, t, k in ((491, 31, 4, 1), (59, 15, 2, 2)):
            self.assertEqual(renew.advance(y, t), x ^ (1 << (k-1)))
            self.assertTrue(renew.write(renew.samples(x, 0, "python")[0]))
            self.assertFalse(renew.write(renew.samples(y, t, "python")[t]))
        for x, y, t in ((15, 3, 2), (127, 7, 4)):
            self.assertEqual(renew.advance(y, t), x)
            self.assertTrue(renew.switches(x))
        self.assertEqual(renew.advance(51), renew.advance(254255, 1) % (1 << 18))
        self.assertTrue(renew.switches(renew.advance(51)))
        wall = [127, 192, 159, 16, 151, 92, 241, 5, 119, 204, 153, 17, 17, 153, 85]
        self.assertTrue(all(any((m >> t & 1) == (m & 1) for t in (1, 2, 4)) for m in wall))
        self.assertTrue(all((m & 1) == (m >> 1 & 1) for m in wall[:6]))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            renew.replay(1, 10)
        with self.assertRaises(ValueError):
            renew.replay(3, 0)


if __name__ == "__main__":
    unittest.main()
