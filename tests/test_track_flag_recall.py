import unittest

from research.general.rule30.rule30 import Program
from research.track_flag.recall.track_flag_recall import date, limits, marker, query, scheduled, verify
from research.track_flag.slate.track_flag_slate import log2, signal, span, ticket
from research.track_flag.slate.track_flag_slate_replay import block, square, window
from research.track_pair_read.overview.track_pair_read_serial import panel


class RecallTest(unittest.TestCase):
    def test_windows(self):
        for p, word, stop in ((Program(("000",)), "1", True),
                              (Program(("001",)), "1", False)):
            board = panel(p)
            for start, expected in ((square(p, word, 4), stop),
                                    (block([word, "", "", ""]), False)):
                for recent in (False, True):
                    requested = []

                    def read(j):
                        requested.append(j)
                        head, m, tail = window(board, j)
                        # Same quiet-band reduction as the Solo replay.
                        detected = marker(head+(0,)*(36+m % 2)+tail[:4])
                        self.assertTrue(detected)
                        self.assertEqual(tail[-1], signal(j))
                        return detected, None if recent else tail[-1]

                    self.assertEqual(verify(p, start+255, read, recent), expected)
                    self.assertEqual(requested, [start+255] if recent
                                     else list(range(start, start+256)))
                    self.assertFalse(verify(p, start+255, lambda _: (False, None), recent))

    def test_payload_interface(self):
        p = Program(("000",))
        last = square(p, "1", 4)+255

        def damaged(j):
            return True, signal(j) ^ (j == last-4)

        self.assertFalse(verify(p, last, damaged))
        self.assertTrue(verify(p, last, damaged, recent=True))
        with self.assertRaises(ValueError):
            verify(p, last-1, damaged)

    def test_absolute_schedule(self):
        # A unit strobe keeps the absolute test timestamps to about one
        # million bits. The universal strobe needs a much larger clock.
        b = 0
        last = (1 << 16)+15
        begin = last-ticket(last)[2]
        t = date(b, last)+span(last)+6
        self.assertEqual(scheduled(b, t), last)
        for recent in (False, True):
            self.assertIsNone(scheduled(b, t-1, recent=recent))
            self.assertIsNone(scheduled(b, t+1, recent=recent))
            self.assertIsNone(scheduled(b, t, r=t, recent=recent))
        edge = 1 << (16*(begin+1))
        self.assertEqual(scheduled(b, t, r=edge), last)
        self.assertIsNone(scheduled(b, t, r=edge+1))
        self.assertEqual(scheduled(b, t, r=t-3*log2(t)//8-13, recent=True), last)
        self.assertIsNone(scheduled(b, t, r=t-3*log2(t)//8-12, recent=True))
        full, narrow, total = limits(t)
        self.assertLessEqual(sum(span(j)+9 for j in range(begin, last+1)), full)
        self.assertLessEqual(span(last)+8, narrow)
        self.assertLessEqual(full, total)
        self.assertGreater((date(b, begin)-4)*log2(t)**16, t)
        self.assertGreater((date(b, begin)-4)**2, t)
        for j in range(begin, last):
            self.assertLess(date(b, j)+span(j)+6, date(b, j+1)-4)

    def test_early_answers(self):
        def forbidden(i):
            self.fail(f"unexpected sample at tick {i}")

        p = Program(("001",))
        for t in (0, 1, 18, 99, 1 << 12, 1 << 128, 1 << 1024):
            for recent in (False, True):
                self.assertFalse(query(p, t, forbidden, recent=recent))
        with self.assertRaises(ValueError):
            scheduled(4, -1)

    def test_large_epoch_counts(self):
        # Count raw samples without constructing the huge timestamps.
        for exponent in (64, 256, 1024):
            e = (1 << exponent)-1
            n, _, slot = ticket(e)
            self.assertEqual(slot+1, 16*n*n)
            self.assertLessEqual(slot+1, log2(e))
            self.assertLessEqual(span(e)+9, 3*(16*(e+1))//8+11)
