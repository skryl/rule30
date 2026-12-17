from itertools import product
from unittest import TestCase
from unittest.mock import patch

from research.compass_queue.overview.compass_queue import encode
from research.compass.tally.compass_tally import Board
from research.double_relay_bobbin_track.retry_rail.double_relay_bobbin_track_retry_rail import Observer
from research.double_relay_bobbin_track.retry_rail_seek.double_relay_bobbin_track_retry_rail_seek import Receiver, Report, replay as seek
from research.double_relay_bobbin_track.retry_tick.double_relay_bobbin_track_retry_tick import bits, initial, read, react, replay, schedule
from research.double_relay_bobbin_track.retry_west.double_relay_bobbin_track_retry_west import moving
from research.general.rule30.rule30 import Program


class TickTests(TestCase):
    def check(self, p, w, length):
        row = encode(p, w)
        with patch.object(Board, "distance", side_effect=AssertionError), \
                patch.object(Board, "offsets", side_effect=AssertionError), \
                patch.object(Program, "states", side_effect=AssertionError), \
                patch.object(Observer, "appointment", side_effect=AssertionError), \
                patch.object(Observer, "block", side_effect=AssertionError):
            log = replay(p, row, length)
        expected = seek(p, row, length)
        table = list(p.states(w, length))
        self.assertEqual(len(log), 2*len(expected)+4)
        self.assertEqual((log[0].date, log[0].site), (initial(p), initial(p)))
        n = 0
        for j, event in enumerate(log):
            k, stage = divmod(j, 2)
            t, x, b, act = event.date, event.site, event.bit, event.action
            self.assertEqual(t-x, k)
            self.assertEqual((t.bit_length()-1) % 2, stage)
            self.assertEqual(react(p, t, b), act)
            self.assertGreater(act.date, t)
            self.assertEqual(act.hold, bool(stage))
            if j+1 < len(log):
                nxt = log[j+1]
                self.assertEqual(nxt.date, act.date)
                self.assertEqual(nxt.site-x, act.date-t-stage)
            if not stage:
                self.assertEqual(react(p, t, 1).date-react(p, t, 0).date, 1 << bits(t))
                self.assertIsNone(act.report)
            else:
                before = log[j-1]
                old, saved = read(p, t)
                self.assertEqual(saved, before.bit)
                if k >= 2:
                    ref = expected[k-2]
                    self.assertEqual((old.value, old.pending), (ref.value, ref.pending))
                    self.assertEqual((before.bit, b), ref.bits)
                    self.assertEqual(act.report, ref.report)
            if act.report is not None:
                tape = table[n][1] if n < len(table) else ""
                self.assertEqual(act.report, Report(tape[:1] or None))
                n += 1
        self.assertEqual(n, length)

    def test_decisions(self):
        for rules in (("",), ("0",), ("1",), ("", "1")):
            for width in range(3):
                for w in product("01", repeat=width):
                    self.check(Program(rules), "".join(w), 3)
        self.check(Program(("01",)), "1", 3)
        self.check(Program(("",)*8), "", 2)

    def test_direct_rule30(self):
        p = Program(("",))
        row = encode(p, "1")
        first = replay(p, row, 1)[:4]
        probes = [(e.date, e.site, 1) for e in first]
        self.assertEqual([int(b) for b in moving(row, probes, None)], [e.bit for e in first])

    def test_steer(self):
        p = Program(("0",))
        row = encode(p, "1")
        a = replay(p, row, 3)
        b = replay(p, row, 3, flip=(15936, 15899))
        self.assertEqual(len(a), 76)
        self.assertEqual(a[:-2], b[:-2])
        self.assertEqual(a[-2].date, b[-2].date)
        self.assertEqual(a[-2].site, b[-2].site)
        self.assertEqual((a[-2].bit, a[-1].bit), (1, 0))
        self.assertEqual((b[-2].bit, b[-1].bit), (0, 1))
        self.assertEqual(a[-1].date-b[-1].date, 1 << 47)
        self.assertEqual(a[-1].site-b[-1].site, 1 << 47)
        self.assertEqual((a[-1].action.report, b[-1].action.report), (Report(None), Report("0")))

    def test_fields(self):
        p = Program(("0",))
        for value in (0, 1, 7, 62, 2**129+127):
            for pending in (None, 0, 1):
                start = schedule(Receiver(p, value, pending), 2**343)
                self.assertGreater(start, 2**343)
                for raw in (0, 1):
                    late = react(p, start, raw).date
                    r, old = read(p, late)
                    self.assertEqual((r.value, r.pending, old), (value, pending, raw))

    def test_invalid(self):
        p = Program(("0",))
        with self.assertRaises(ValueError):
            react(p, -1, 1)
        with self.assertRaises(ValueError):
            react(p, initial(p), 2)
        with self.assertRaises(ValueError):
            replay(p, encode(p, ""), -1)
