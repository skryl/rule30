import unittest

from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row
from research.tag_relay.sixteen.tag_relay_sixteen import board
from research.tag_relay.sixteen_alarm.tag_relay_sixteen_alarm import COLUMN, DATES, ROW, read, readings, wave


class SixteenAlarm(unittest.TestCase):
    def test_fixed(self):
        self.assertEqual(len(set(DATES)), 16)
        for i, d in enumerate(DATES):
            self.assertEqual(readings(board(i), backend="python"), ([d], [d], [d]))

    def test_changed_east(self):
        for i, d in enumerate(DATES):
            source = board(i)
            row = Row(cone(source, -64, 817), -64, source.left, "10110001")
            self.assertEqual(read(row, backend="python"), i)
            self.assertEqual(readings(row)[2], [d])
            _, bits = sample(row, [(d+j, 0, 1) for j in range(240)])
            self.assertEqual(bits, [wave(j) for j in range(240)])

    def test_short(self):
        _, rows = sample(board(0), [(286+j, -16, 17) for j in range(17)])
        self.assertNotEqual(DATES[0], 286)
        self.assertEqual(rows[0][1:], ROW[1:])
        self.assertNotEqual(rows[0][0], ROW[0])
        column = "".join(r[-1] for r in rows)
        self.assertEqual(column[:16], COLUMN[:16])
        self.assertNotEqual(column[-1], COLUMN[-1])
