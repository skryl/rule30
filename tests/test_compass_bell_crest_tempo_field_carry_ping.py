import random
import unittest

from research.tempo.field_carry_ping import compass_bell_crest_tempo_field_carry_ping as ping
from research.general.orbits.orbits import EXE
from research.watch_head.fork.watch_head_fork import PRELOAD


class PingTests(unittest.TestCase):
    def test_no_alignment_needed(self):
        p = ping.PERIOD
        for start in (0, 12, p-1):
            column = ["0"]*(3*p+start+1)
            column[start] = column[start+p-ping.GAP] = "1"
            self.assertEqual(ping.scan("".join(column)),
                             ((start+2*p,), (start+2*p, start+3*p)))
            self.assertEqual(ping.scan("".join(column[:start+2*p])), ((), ()))

    def test_every_tick(self):
        p, g = ping.PERIOD, ping.GAP
        rng = random.Random(7803)
        s = "".join(rng.choices("01", k=3*p+7000))
        def test(t, n):
            return (t >= p*(n+1) and s[t] == s[t-g] == "0"
                    and s[t-g-p*n] == s[t-p*(n+1)] == "1")
        first = tuple(i for i in range(len(s)) if test(i, 1))
        all_marks = tuple(i for i in range(len(s)) if test(i, 1) or test(i, 2))
        self.assertEqual(ping.scan(s), (first, all_marks))

    def test_invalid(self):
        self.assertEqual(ping.scan(""), ((), ()))
        with self.assertRaises(ValueError):
            ping.scan("2")
        with self.assertRaises(ValueError):
            ping.replay("", extra=-1)

    @unittest.skipUnless(PRELOAD.is_file() and EXE.is_file(), "needs fast tools")
    def test_returns(self):
        result = ping.replay("1")
        self.assertEqual(result.onsets, (755333,))
        self.assertEqual(result.reports, (755333, 755333+ping.PERIOD))
        self.assertEqual(len(result.steps), 2)
