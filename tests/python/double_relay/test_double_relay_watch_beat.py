import unittest

from research.double_relay.watch_beat.double_relay_watch_beat import decode, first_break
from research.double_relay.watch_column.double_relay_watch_column import Geometry, install, replay


class BeatTest(unittest.TestCase):
    def test_literal_column(self):
        for x in (0, 1, 2, 7, 8, 31):
            for y in (0, 1, 2, 3, 4, 5, 6, 17):
                ordinary = x == 0 and y % 2 == 0
                machine = install(x, y)
                for edit, active in ((None, ordinary), ("pc", x == 0 and y % 2 == 1),
                                     ("sign", x == 1 or (x == 0 and y % 2 == 1)),
                                     ("pin", not ordinary)):
                    trace = replay(machine, edit=edit)
                    t = first_break(iter(trace.column))
                    self.assertEqual(trace.terminal, int(active))
                    self.assertEqual(t, trace.date+1 if active else None)
                    self.assertEqual(trace.spatial, t-1 if active else None)
                    self.assertEqual(trace.temporal, trace.spatial)
                    idle = ("01111011111" * len(trace.column))[:len(trace.column)]
                    self.assertEqual(trace.column[:t], idle[:t])
                    if active and edit is None:
                        self.assertEqual(decode(t), (x, y))

    def test_domain(self):
        ordinary = {Geometry(1, y+1).date(y)+1: (0, y) for y in range(0, 200, 2)}
        for tick in range(3500):
            if tick in ordinary:
                self.assertEqual(decode(tick), ordinary[tick])
            else:
                with self.assertRaises(ValueError):
                    decode(tick)
        for y in (10**40, 10**40+2, 10**40+4):
            self.assertEqual(decode(Geometry(1, y+1).date(y)+1), (0, y))
        for tick in (-1, True, 512.0):
            with self.assertRaises(ValueError):
                decode(tick)

    def test_late_observer(self):
        for y in range(5):
            trace = replay(install(0, y, Geometry(3, 10)))
            for offset in (0, 1, 7, 13, trace.date-10):
                self.assertEqual(first_break(trace.column[offset:]),
                                 None if y % 2 else trace.date+1-offset)

    def test_bad_stream(self):
        self.assertIsNone(first_break([]))
        self.assertEqual(first_break([1]*11+[0]), 11)
        with self.assertRaises(ValueError):
            first_break("01X")
        with self.assertRaises(ValueError):
            first_break("0"*11+"1")
