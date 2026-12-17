"""The complete local route table, first-hit law and quarter-period selector."""

import itertools
import unittest

from research.penta_toll_east.strike_grid_cadence.penta_toll_east_strike_grid_cadence import (
    BELL_PACKET, GATES, OPS, PHASE, WORDS, advance, contact, fixed_prefix, flight,
    rotation, schedule,
)


class Cadence(unittest.TestCase):
    def test_routes(self):
        for q, gate, raw in itertools.product(WORDS, OPS, (0, 1)):
            slot = contact(q, gate, raw)
            target = BELL_PACKET[WORDS.index(slot.after)]
            first, second, last = flight(gate, slot.label)
            self.assertEqual(first == 0, slot.pulse)
            self.assertEqual(second == 0, slot.pulse)
            self.assertEqual(last, PHASE[target])
            self.assertEqual(slot.pulse, q == "")
            if q == "1":
                self.assertEqual(slot.after, "0" if gate[raw] == "1" else "11")
            if q == "":
                self.assertEqual(slot.after, "0")
        with self.assertRaises(ValueError):
            advance("1", "00", 3)

    def test_selector(self):
        for a, b in itertools.product((0, 1), repeat=2):
            vector = a, b, 1-a, 1-b
            k = rotation(a, b)
            self.assertIn(k, range(4, 8))
            self.assertEqual([vector[(k+i) % 4] for i in range(4)], [1, 1, 0, 0])
            for bit, tail in itertools.product((0, 1), range(11)):
                self.assertEqual(vector[(k+2+bit+4*tail) % 4], 0)

    def test_startup_patch(self):
        for d in (2, 6, 10):
            data = fixed_prefix(d)
            self.assertEqual(data.count("1"), 4)
            self.assertEqual(data.count("0"), len(data)-4)
            for i in (0, 2+d, 672990+d, 672990+d+8388608):
                self.assertEqual(data[i], "1")
            self.assertEqual(len(data), 672991+d+8388608)
        with self.assertRaises(ValueError):
            fixed_prefix(0)

    def test_padding(self):
        pitch = 16*2097152*(50*2097152+4)
        self.assertEqual(pitch, 3518437343100928)
        for level in range(128):
            size = (2**(level+1)+2)*pitch + 2*2097152
            self.assertEqual((22-size % 12) % 12, 2 if level % 2 == 0 else 6)
        for d, observed in ((2, "000100"), (6, "000100"), (10, "010001")):
            end = list(schedule(map(int, observed)))[-1]
            self.assertEqual(end.after, "0" if d == 10 else "11")

    def test_second_grant(self):
        for raw in ("00010000000001010000", "00010000000000010000"):
            self.assertEqual(len(raw), 20)
            self.assertEqual((raw[5], raw[19]), ("0", "0"))
            history = list(schedule(map(int, raw)))
            self.assertTrue(all(not s.pulse for s in history))
            self.assertEqual(history[-1].after, "11")
        self.assertEqual(35*524288+69537, 18419617)

    def test_period(self):
        for i in range(100):
            self.assertEqual(i % 2 == 1 and GATES[i % 7] == "01", i % 14 == 5)
        for hits in ((), (0, 1), (5,), (5, 19), (19,), (33,), (6, 20)):
            readings = [int(i in hits) for i in range(40)]
            entries = list(schedule(readings))
            first = next((i for i in hits if i % 14 == 5), 40)
            self.assertEqual([i for i, s in enumerate(entries) if s.pulse],
                             list(range(first+2, 40, 2)))
        self.assertEqual([s.after for s in schedule([0]*6, ["11"])],
                         ["1", "0", "", "0", "", "0"])
