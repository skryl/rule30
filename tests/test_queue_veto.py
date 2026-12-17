from unittest import TestCase

from research.compass.siren.compass_siren import FLAG, encode, trace
from research.queue_veto.overview.queue_veto import LIVE, TABLE, deletion, pair, witness


class QueueVeto(TestCase):
    def test_matching_clock(self):
        for m in (1, 2, 3, 11, 13, 37, 41, 256, 533, 6001):
            c = witness(m, lo=4)
            self.assertGreater(c.delay, 0)
            self.assertEqual(c.delay % m, 0)
            self.assertGreater(c.loud_start, 0)
            self.assertEqual(c.loud_start+c.delay, c.quiet_start+2*c.unit)
            self.assertEqual(c.loud_start+c.unit+c.delay, c.quiet_start+3*c.unit)
            self.assertEqual(len(c.loud), len(c.quiet))
            self.assertLessEqual(len(c.loud), 5*(4+m+4))
            for i in range(5):
                self.assertEqual(c.loud[i::5].count("1"), c.quiet[i::5].count("1"))

    def test_generated_read(self):
        for m in (1, 11, 533):
            for bit, word in zip("01", pair(m), strict=True):
                n = len(word)+4
                source = list(TABLE.program.states(word, n+51))
                self.assertEqual(source[n], (TABLE.mark, bit+LIVE))
                self.assertFalse(any(i == TABLE.mark and w.startswith("1")
                                     for i, w in source[:n]))
                if bit == "0":
                    self.assertEqual(source[n+1::5], [(0, LIVE)]*11)
                before, after = list(trace(TABLE, word, 4*n+1))[-2:]
                self.assertEqual(before.tape, bit+"000"+encode(LIVE))
                self.assertEqual(before.appendant, FLAG if bit == "1" else "")
                self.assertEqual(after.burst, bit == "1")

    def test_panel(self):
        normal = deletion("python")[1]
        edited = deletion("python", veto=True)[1]
        self.assertEqual(normal[:3], edited[:3])
        self.assertNotEqual(normal[-1], edited[-1])
        self.assertEqual(deletion()[1], normal)
        self.assertEqual(deletion(veto=True)[1], edited)

    def test_reject(self):
        for args in ((0, 0), (1, -1)):
            with self.assertRaises(ValueError):
                witness(*args)
