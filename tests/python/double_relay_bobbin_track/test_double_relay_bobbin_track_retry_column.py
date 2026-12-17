"""One-column pulses on unmodified blank Queue encodings."""

from itertools import islice
from unittest import TestCase
from unittest.mock import patch

from research.compass_queue.overview.compass_queue import Observer, encode, header, launch
from research.compass.tally.compass_tally import Board
from research.double_relay_bobbin_track.retry_column.double_relay_bobbin_track_retry_column import Plan, contrast, windows
from research.general.rule30.rule30 import Program


class Column(TestCase):
    def test_one_column(self):
        p = Program(("1",))
        for w, expected in (("0", None), ("00", "0"), ("01", "1")):
            for arm in range(9):
                trial = contrast(p, w, 1, 192, 5, arm=arm)
                self.assertEqual(trial.answer, expected)
                self.assertEqual(trial.distances, (17, 19))
                self.assertEqual(trial.sites, (48822,))
                samples = trial.samples
                self.assertEqual([(t, b) for t, c, b in samples[:8-arm]],
                                 [(t, "0") for t in range(48832+arm, 48840)])
                suffix = [(48840, "1"), (48841, "0" if w == "01" else "1")]
                if w != "01":
                    suffix.append((48843, "1" if w == "0" else "0"))
                self.assertEqual([(t, b) for t, c, b in samples[8-arm:]], suffix)

    def test_coincident_stations(self):
        p = Program(("", "1"))
        for w, expected, pattern in (("0", None, "110"), ("00", "0", "111"), ("01", "1", "10")):
            for arm in (0, 12, 13):
                trial = contrast(p, w, 1, 768, 0, single=False, arm=arm)
                self.assertEqual(trial.answer, expected)
                self.assertEqual(trial.distances, (27, 28))
                self.assertEqual(trial.sites, (31473,))
                self.assertEqual("".join(b for t, c, b in trial.samples),
                                 "0"*(13-arm)+pattern)

    def test_generated_veto(self):
        for single in (False, True):
            for copy in (5, 6, 12):
                for veto, expected in ((5, "0"), (None, None)):
                    self.assertEqual(contrast(Program(("1",)), "0", 1, 192, copy,
                                              single=single, veto=veto).answer, expected)

    def trial(self, rules, word, length, plan):
        p = Program(rules)
        q = Board(0, header(p))
        obs = Observer(encode(p, word), len(rules), len(q.data))
        visits = list(islice(windows(obs, plan), len(word)+1+length))
        scan = visits[:len(word)+1]
        self.assertEqual([v.answer for v in scan], [*word, None])
        work = visits[len(scan):]
        self.assertTrue(all(v.scan for v in scan))
        self.assertTrue(all(not v.scan for v in work))
        expected = list(p.states(word, length))
        for n, v in enumerate(work):
            tape = expected[n][1] if n < len(expected) else ""
            self.assertEqual(v.answer, tape[:1] or None)
            self.assertEqual(v.nominal, q.P*(launch(3*n, tape)-launch(0, word)))
        cutoff = count = 0
        for v in visits:
            step = plan(v.scan, v.index)
            self.assertGreater(v.release, cutoff+(q.P << (3*v.index+3))*step.missed)
            self.assertTrue(all(c in v.sites and v.release <= t <= v.deadline
                                for t, c, b in v.samples))
            self.assertEqual([t for t, _, _ in v.samples],
                             sorted(t for t, _, _ in v.samples))
            self.assertLessEqual(len(v.sites), 1 if step.single else 2)
            for t, c, b in v.samples:
                self.assertEqual(obs.samples[t, c, 1], b)
            count += len(v.samples)
            cutoff = v.deadline
        # One header observation and only the recorded site traces.
        self.assertEqual(len(obs.samples), count+1)
        return obs, work

    def test_veto_after_earlier_reads(self):
        p = Program(("",))
        for single in (True, False):
            obs, work = self.trial(p.rules, "", 2, lambda s, n: Plan(single))
            q = obs.board()
            trial = work[1]
            unit = q.P << 3
            copy = work[0].deadline//(8*unit)
            tick = trial.nominal+unit*(3+8*(copy+1))
            site = tick-q.distance(5)
            self.assertLess(work[0].deadline, tick)
            self.assertLess(tick, trial.release)
            self.assertEqual(obs.window(tick, site-tick, site-tick+1), "1")
            args = p, "", 1, trial.nominal, copy
            raw = contrast(*args, single=single)
            self.assertEqual(raw.samples, trial.samples)
            flipped = contrast(*args, single=single, veto=copy+1)
            self.assertEqual((raw.answer, flipped.answer), (None, "0"))

    def test_both_passes(self):
        for single in (True, False):
            _, work = self.trial(("0",), "1", 3, lambda s, n: Plan(single, arm=99))
            self.assertEqual([v.answer for v in work], ["1", "0", None])
            _, work = self.trial(("1",), "1", 3, lambda s, n: Plan(single, missed=n % 2))
            self.assertEqual([v.answer for v in work], ["1"]*3)

    def test_switch_and_skip(self):
        _, work = self.trial(("",), "1", 4,
                             lambda s, n: Plan(single=(n % 2 == 0), power=int(s),
                                               missed=2 if s else n % 2, arm=n))
        self.assertEqual([v.answer for v in work], ["1", None, None, None])

    def test_eight_uncalibrated(self):
        with patch("research.double_relay_bobbin_track.retry_column.double_relay_bobbin_track_retry_column.calibration", side_effect=AssertionError):
            _, work = self.trial(("",)*8, "", 2, lambda s, n: Plan(False))
            self.assertEqual([v.answer for v in work], [None, None])

    def test_full_light_cone(self):
        obs, _ = self.trial(("",), "", 1, lambda s, n: Plan(not s))
        obs.verify("python")
        for veto in (0, None):
            args = Program(("",)), "", 0, 0, 0
            clipped = contrast(*args, veto=veto, single=False)
            self.assertEqual(clipped, contrast(*args, veto=veto, single=False,
                                               full=True, backend="python"))

    def test_bad_plan(self):
        for p in (Plan(missed=-1), Plan(arm=-1), Plan(power=-1)):
            with self.assertRaises(ValueError):
                self.trial(("",), "", 1, lambda s, n: p)
