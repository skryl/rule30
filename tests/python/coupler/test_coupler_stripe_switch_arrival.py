import unittest
from itertools import product

from research.coupler.stripe_switch.coupler_stripe_switch_arrival import (
    LETTERS, PACKETS, cells, check_packets, first, race, replay, sheet,
)
from research.coupler.stripe_switch.coupler_stripe_switch_table import template
from research.general.orbits.orbits import EXE


class ArrivalTests(unittest.TestCase):
    def test_literals(self):
        check_packets()
        self.assertEqual(len(set(LETTERS)), 8)
        self.assertEqual(len(set(PACKETS)), 8)
        slots = race((0, 0, 0, 0), (0, 1, 0, 1))
        self.assertEqual(slots, {0: 0, 1: 3, 2: 4, 3: 7})
        row = sheet(slots)
        for j, index in slots.items():
            shift, value = PACKETS[index]
            start = 980*j+140+shift
            self.assertEqual(row.data[start:start+249], cells(value))

    def test_no_marker_anywhere_on_background(self):
        self.assertIsNone(replay({}, "python")[1])
        for t in range(7):
            word = "".join(str(w >> t & 1) for w in template())
            for pattern in LETTERS:
                self.assertNotIn(pattern, word+word[:12])

    def test_all_first_writes(self):
        for i in range(8):
            report = replay({0: i}, "python")[1]
            mode, q = divmod(i, 2)
            self.assertEqual(report, (604+PACKETS[i][0], mode, q, (q, 1, 1-q, 0)[mode], mode >> 1))
        with self.assertRaises(ValueError):
            first([LETTERS[0]])

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast for distributed races")
    def test_four_senders(self):
        check_packets("auto")
        for i, q in product(range(4), range(2)):
            counts = tuple(2 if lane < i else 1 for lane in range(4))
            values = tuple(q if lane == i else 1-q for lane in range(4))
            report = replay(race(counts, values))[1]
            self.assertEqual(report[1:], (i, q, (q, 1, 1-q, 0)[i], i >> 1))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            sheet({0: 8})
        with self.assertRaises(ValueError):
            race((1, 2, -1, 3), (1, 1, 0, 1))
