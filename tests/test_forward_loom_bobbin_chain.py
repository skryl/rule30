import unittest

from research.forward_loom_bobbin.chain.forward_loom_bobbin_chain import INPUTS, P, Y, replay, scan, tape
from research.forward_loom_bobbin.fifo.forward_loom_bobbin_fifo import SOURCE


class ChainTests(unittest.TestCase):
    def test_raw_source(self):
        for x, y in INPUTS:
            w = tape(x, y)
            self.assertEqual(len(w), 386)
            out = replay(x, y)
            actual = list(SOURCE.states(w, out.time))
            self.assertEqual(actual[-1][1], out.remaining)
            self.assertEqual(out.empty, x != y)
            if out.empty:
                self.assertEqual(out.time, 1974 if x else 1918)
            for b, report in zip((x, y, 1-x*y), out.reports, strict=True):
                t = report.command
                self.assertEqual(actual[t][0], b)
                self.assertEqual(actual[t][1][0], '1')
                self.assertEqual(actual[t+1][1], actual[t][1][1:]+(P, Y)[b])

    def test_one_edit(self):
        for x, y in INPUTS:
            w = tape(x, y)
            out = replay(x, y, True)
            t, i = out.edit
            p, original = list(SOURCE.states(w, t))[-1]
            self.assertEqual(original[i], '1')
            edited = original[:i]+'0'+original[i+1:]
            states = list(SOURCE.states(edited, out.time-t, p))
            self.assertEqual(states[-1][1], out.remaining)
            q, ones = scan(out.time, out.remaining)
            self.assertTrue(ones)
            self.assertEqual(q, 4)
            self.assertNotIn(3, ones)
