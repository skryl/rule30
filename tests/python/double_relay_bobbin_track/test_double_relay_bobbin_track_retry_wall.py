from itertools import product
from unittest import TestCase
from unittest.mock import patch

from research.compass_queue.overview.compass_queue import encode
from research.compass.tally.compass_tally import Board
from research.double_relay_bobbin_track.retry_rail.double_relay_bobbin_track_retry_rail import Observer
from research.double_relay_bobbin_track.retry_rail_seek.double_relay_bobbin_track_retry_rail_seek import Report, replay as rail
from research.double_relay_bobbin_track.retry_wall.double_relay_bobbin_track_retry_wall import Controller, replay
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program


class WallTests(TestCase):
    def check(self, p, w, length):
        row = encode(p, w)
        with patch.object(Board, "distance", side_effect=AssertionError), \
                patch.object(Board, "offsets", side_effect=AssertionError), \
                patch.object(Program, "states", side_effect=AssertionError), \
                patch.object(Observer, "appointment", side_effect=AssertionError), \
                patch.object(Observer, "block", side_effect=AssertionError):
            events = replay(p, row, length)
        reference = rail(p, row, length)
        table = list(p.states(w, length))
        self.assertEqual(len(events), len(reference)+2)
        pending = None
        wall = n = 0
        for k, event in enumerate(events):
            # Fresh control after each hold from the observed wall time.
            listener = Controller(p)
            self.assertEqual((wall, pending), (event.start, event.pending))
            self.assertEqual(listener.appointments(wall, pending), event.ticks)
            a, b = event.ticks
            self.assertTrue(wall < a < b < event.next_hold)
            self.assertEqual(event.sites, (a-k, b-k))
            self.assertEqual(b-a, listener.period << event.rank)
            if k >= 2:
                expected = reference[k-2]
                self.assertEqual(listener.recover(wall), expected.value)
                self.assertEqual(pending, expected.pending)
                self.assertEqual(event.rank, expected.rank)
                self.assertEqual(event.bits[0] != event.bits[1], expected.bits[0] != expected.bits[1])
                if event.bits[0] != event.bits[1]:
                    self.assertEqual(event.bits, expected.bits)
                self.assertEqual(event.report, expected.report)
            result, wall, pending = listener.decide(wall, pending, *event.bits)
            self.assertEqual(result, event.report)
            self.assertEqual((wall, pending), (event.next_hold, event.next_pending))
            if result is not None:
                tape = table[n][1] if n < len(table) else ""
                self.assertEqual(result, Report(tape[:1] or None))
                n += 1
        self.assertEqual(n, length)
        return events

    def test_boundary_and_generated(self):
        for rules in (("",), ("0",), ("1",), ("", "1")):
            for width in range(3):
                for w in product("01", repeat=width):
                    self.check(Program(rules), "".join(w), 3)
        self.check(Program(("01",)), "1", 3)
        self.check(Program(("",)*8), "", 2)

    def test_raw_origin(self):
        p = Program(("0",))
        row = encode(p, "1")
        first = replay(p, row, 1)[0]
        asks = [(t, s, 1) for t, s in zip(first.ticks, first.sites)]
        self.assertEqual(tuple(map(int, sample(row, asks)[1])), first.bits)

    def test_changed_schedule(self):
        p = Program(("0",))
        row = encode(p, "1")
        normal = replay(p, row, 3)
        changed = replay(p, row, 3, flip=(15936, 15899))
        self.assertEqual(normal[:-1], changed[:-1])
        a, b = normal[-1], changed[-1]
        self.assertEqual((a.start, a.ticks), (369102400, (385891904, 385908288)))
        self.assertEqual((a.start, a.ticks), (b.start, b.ticks))
        self.assertEqual(a.sites, b.sites)
        self.assertEqual((a.bits, b.bits), ((1, 0), (0, 1)))
        self.assertEqual((a.report, b.report), (Report(None), Report("0")))
        self.assertEqual((a.next_hold, b.next_hold), (1073774144, 1073757760))

    def test_invalid(self):
        p = Program(("0",))
        c = Controller(p)
        with self.assertRaises(ValueError):
            c.recover(1)
        with self.assertRaises(ValueError):
            c.recover(-1)
        with self.assertRaises(ValueError):
            c.appointments(0, 7)
        with self.assertRaises(ValueError):
            c.decide(0, None, 0, 4)
        with self.assertRaises(ValueError):
            replay(p, encode(p, ""), -1)
