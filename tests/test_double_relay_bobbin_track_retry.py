"""Fixed raw comparisons, changing omissions, actual clock order."""
from itertools import islice
from unittest import TestCase
from unittest.mock import patch

from research.compass_queue.overview.compass_queue import Observer, encode, header, launch
from research.compass.tally.compass_tally import Board
from research.double_relay_bobbin_track.retry.double_relay_bobbin_track_retry import CHANNELS, decode, default, windows
from research.general.rule30.rule30 import Program


class Retry(TestCase):
    def trial(self, rules, word, length, plan=default):
        p = Program(rules)
        x = encode(p, word)
        q = Board(0, header(p))
        obs = Observer(x, len(rules), len(q.data))
        records = list(islice(windows(obs, plan), len(word)+1+length))
        scan = records[:len(word)+1]
        self.assertEqual([r.answer for r in scan], [*word, None])
        self.assertTrue(all(r.scan for r in scan))
        last = 0
        for v in records:
            self.assertGreater(v.start, last)
            self.assertEqual(len(v.pair), 2)
            gone, _ = plan(v.scan, v.index)
            self.assertEqual({r.channel for r in v.pair}, set(CHANNELS)-{gone})
            for c in v.pair:
                self.assertLessEqual(v.start, c.tick)
                self.assertLessEqual(c.tick, v.end)
                self.assertEqual(obs.samples[c.tick, c.site, 1], str(c.value))
            last = v.end
        work = records[len(scan):]
        self.assertFalse(any(r.scan for r in work))
        expected = list(p.states(word, length))
        for i, v in enumerate(work):
            tape = expected[i][1] if i < len(expected) else ""
            self.assertEqual(v.answer, tape[:1] or None)
            self.assertEqual(v.nominal, q.P*(launch(3*i, tape)-launch(0, word)))
        self.assertEqual(len(obs.samples), 1+2*len(records))
        return work, obs

    def test_truth_table(self):
        for r in (0, 1):
            for answer, abc in ((None, (1, r, 1)), ("0", (1, 1-r, 0)), ("1", (0, 0, r))):
                self.assertEqual(sum(abc) % 2, r)
                for gone in CHANNELS:
                    kept = {k: b for k, b in zip(CHANNELS, abc) if k != gone}
                    self.assertEqual(decode(kept, r), answer)

    def test_all_omissions(self):
        for gone in CHANNELS:
            work, _ = self.trial(("0",), "1", 3, lambda scan, n: (gone, 0))
            self.assertEqual([v.answer for v in work], ["1", "0", None])
            self.assertEqual([v.end for v in work], [2240, 7744, 48704])

    def test_unknown_length(self):
        plan = lambda scan, n: (CHANNELS[(n+int(scan)) % 3], n % 2)
        repeated, _ = self.trial(("1",), "1", 3, plan)
        self.assertEqual([r.answer for r in repeated], ["1"]*3)
        # The first zero is older input and the second was written on turn zero.
        changed, _ = self.trial(("0", ""), "10", 3, plan)
        self.assertEqual([r.answer for r in changed], ["1", "0", "0"])
        self.assertEqual([r.nominal for r in changed], [0, 65792, 71936])

    def test_repeated_empty(self):
        work, _ = self.trial(("",), "0", 4,
                             lambda scan, n: (CHANNELS[n % 3], 11 if scan else 0))
        self.assertEqual([r.answer for r in work], ["0", None, None, None])
        self.assertEqual(work[-1].lag, 1)

    def test_eight_without_calibration(self):
        with patch("research.double_relay_bobbin_track.retry.double_relay_bobbin_track_retry.calibration", side_effect=AssertionError):
            work, _ = self.trial(("",)*8, "", 2)
            self.assertEqual([v.answer for v in work], [None, None])

    def test_full_cone(self):
        # An independent ordinary Rule 30 update checks every physical read.
        _, obs = self.trial(("",), "", 2, lambda b, n: (CHANNELS[n], n))
        obs.verify("python")
