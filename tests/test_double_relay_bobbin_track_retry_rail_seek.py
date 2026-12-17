from itertools import product
from unittest import TestCase
from unittest.mock import patch

from research.compass_queue.overview.compass_queue import encode
from research.compass.tally.compass_tally import Board
from research.double_relay_bobbin_track.retry_rail.double_relay_bobbin_track_retry_rail import Observer
from research.double_relay_bobbin_track.retry_rail_double.double_relay_bobbin_track_retry_rail_double import replay as calibrated
from research.double_relay_bobbin_track.retry_rail_seek.double_relay_bobbin_track_retry_rail_seek import Receiver, Report, replay
from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program


class SeekTests(TestCase):
    def check(self, p, word, commands):
        row = encode(p, word)
        with patch.object(Board, "distance", side_effect=AssertionError), \
                patch.object(Board, "offsets", side_effect=AssertionError), \
                patch.object(Observer, "appointment", side_effect=AssertionError), \
                patch.object(Program, "states", side_effect=AssertionError):
            events = replay(p, row, commands)
        reference = calibrated(p, row, commands)
        source = list(p.states(word, commands))
        path = Observer(p)
        hits = [h for v in reference for h in v.hits]
        last = -1
        matched = 0
        state = (0, None)
        for k, e in enumerate(events, 2):
            self.assertEqual(e.index, k)
            self.assertEqual((e.value, e.pending), state)
            # Restart at every hold from just that register and trit.
            reader = Receiver(p, *state)
            a, b = reader.offsets()
            self.assertEqual(e.ticks, (path.block(k)+a, path.block(k)+b))
            self.assertEqual(b-a, path.q.P << e.rank)
            self.assertLess(last, e.ticks[0])
            self.assertLess(e.ticks[1], path.block(k+1))
            self.assertEqual([t-path.site(t) for t in e.ticks], [k, k])
            last = e.ticks[1]
            self.assertEqual(reader.push(*e.bits), e.report)
            state = reader.value, reader.pending
            if e.bits[0] == e.bits[1]:
                self.assertEqual(state, (e.value, e.pending))
                self.assertIsNone(e.report)
                continue
            hit = hits[matched]
            self.assertEqual((e.rank, e.ticks[0], e.bits[0]), (hit.rank, hit.tick, hit.bit))
            if matched % 2:
                n = matched//2
                tape = source[n][1] if n < len(source) else ""
                self.assertEqual(e.report, Report(tape[:1] or None))
                self.assertEqual(e.report.answer, reference[n].answer)
            else:
                self.assertIsNone(e.report)
            matched += 1
        self.assertEqual(matched, 2*commands)
        return events

    def test_exhaustion_and_growth(self):
        for rules in (("",), ("0",), ("1",), ("", "1")):
            for length in range(3):
                for bits in product("01", repeat=length):
                    self.check(Program(rules), "".join(bits), 3)
        self.check(Program(("",)*8), "", 2)
        self.check(Program(("01",)), "1", 3)

    def test_two_bits_per_hold(self):
        p = Program(("0",))
        events = self.check(p, "1", 3)
        self.assertEqual(len(events), 36)
        found = [e for e in events if e.bits[0] != e.bits[1]]
        self.assertEqual([e.index for e in found], [16, 24, 27, 29, 36, 37])
        self.assertEqual([e.value for e in found], [0, 0, 0o41, 0o41, 0o71, 0o71])
        self.assertEqual([e.report.answer for e in found if e.report], ["1", "0", None])
        self.assertEqual(events[-1].ticks, (2**117+15936, 2**117+32320))
        # Independently cross-check both readings on the first hold used.
        row = encode(p, "1")
        requests = [(t, t-2, 1) for t in events[0].ticks]
        self.assertEqual(tuple(map(int, sample(row, requests)[1])), events[0].bits)

    def test_late_intervention(self):
        p = Program(("0",))
        row = encode(p, "1")
        a = replay(p, row, 3)
        b = replay(p, row, 3, flip=(15936, 15899))
        self.assertEqual(a[:-1], b[:-1])
        self.assertEqual(a[-1].ticks, b[-1].ticks)
        self.assertEqual(a[-1].bits, (1, 0))
        self.assertEqual(b[-1].bits, (0, 1))
        self.assertEqual((a[-1].report, b[-1].report), (Report(None), Report("0")))

    def test_no_hidden_clock(self):
        p = Program(("1",))
        r = Receiver(p)
        before = r.offsets()
        for _ in range(25):
            self.assertIsNone(r.push(1, 1))
            self.assertEqual((r.value, r.pending, r.offsets()), (0, None, before))
        self.assertIsNone(r.push(0, 1))
        self.assertEqual(r.pending, 0)
        for _ in range(10):
            self.assertIsNone(r.push(0, 0))
        self.assertEqual(r.push(1, 0), Report("1"))

    def test_invalid(self):
        p = Program(("0",))
        with self.assertRaises(ValueError):
            Receiver(p, -1)
        with self.assertRaises(ValueError):
            Receiver(p, 0, 2)
        with self.assertRaises(ValueError):
            Receiver(p).push(2, 1)
        with self.assertRaises(ValueError):
            replay(p, encode(p, ""), -1)
