import os
import unittest

from research.general.grid_revisit import grid_revisit_majority_signed_zero as zero
from research.general.grid_revisit.grid_revisit_visit import feed


class SignedZeroTests(unittest.TestCase):
    def test_editable(self):
        for n in range(11):
            program, bits = "A"*n, "1"*n
            a = zero.replay(program, bits)
            self.assertEqual(a.count(), n)
            memory = 0
            for j, u in enumerate(a.slots[:n//2+1]):
                h, k, b = j%2, (j//2)%2, int(2*j < n)
                self.assertEqual(u.memory, f"{memory:016b}"[::-1])
                self.assertEqual(u.emitted, f"0{b}")
                self.assertEqual(u.write, f"{h}{1^b^h}")
                self.assertEqual(u.gated, f"{k}{b & (1-h)}")
                self.assertEqual(u.further, (1-h) & (k | (1-b)))
                memory = feed(memory, zero.CLOCK) & 65535

    def test_arithmetic(self):
        jobs = (zero.script.Op(6, 1), zero.script.Sub("000"))
        for p, bits in (("AAEOAOESSS", "1100100111"), ("AOOO", "0000"),
                        ("AWVO", "1110"), ("AAASSS", "111111")):
            count = list(zero.signed.expected(p, bits))[-1]
            x = zero.replay(p, bits, jobs=jobs)
            y = zero.replay(p, bits, jobs=jobs, flip=True)
            self.assertEqual(x.count(), count)
            for j, a in enumerate(x.phases[1:]):
                self.assertEqual(a, f"0{(j%2)^int(count>0)}")
                if j > 0:
                    self.assertNotEqual(a, y.phases[j+1])
            self.assertEqual(x.states, "100" if count else "011")
            self.assertEqual(y.states, "011" if count else "100")
            self.assertEqual(x.answers, ("000" if count else "111",))

    def test_mode(self):
        for p in ("AAAAAA", "AOOOOOO", "AAEOAOESSS"):
            for bits in ("1"*len(p), "1"+"0"*(len(p)-1), "0"*len(p)):
                count = list(zero.signed.expected(p, bits))[-1]
                for a in (0, 1):
                    for v in (0, 1):
                        y = zero.mode_trial(p, bits, a, v)
                        self.assertEqual(y.count, count)
                        for j, (x, z) in enumerate(zip(y.slots, y.corrected)):
                            h, k, b = j%2, (j//2)%2, int(2*j < count)
                            first = v ^ h ^ (a & (k ^ (len(p)%2)))
                            second = 1 ^ h ^ a ^ b
                            self.assertEqual(x.emitted, f"0{a^b}")
                            self.assertEqual(x.write, f"{first}{second}")
                            self.assertEqual(z.write, f"{first^k}{second^1}")

    def test_pins(self):
        p = "AESVWO"
        t = zero.layout(p, 6, ())
        x = t.row(0)
        for i in range(len(p)):
            y = t.row(1 << i)
            self.assertEqual([x.start+k for k, (b, c) in enumerate(zip(x.data, y.data)) if b != c],
                             [t.pins[i]])
        v = zero.mode_layout(p, "000000", 1, 1)
        u = zero.mode_layout(p, "000000", 1, 0)
        w = zero.mode_layout(p, "000000", 0, 0)
        self.assertEqual(v.data[:4], "1101")
        self.assertEqual(v.data[1:], u.data[1:])
        self.assertEqual(v.data[4:], w.data[4:])

    @unittest.skipUnless(os.getenv("RULE30_SHIFT_DOCK") and zero.EXE.is_file(),
                         "requires the native detector")
    def test_alarm(self):
        x = zero.replay("AS", "10", alarm=True)
        y = zero.replay("AS", "11", alarm=True)
        z = zero.replay("AS", "10", alarm=True, flip=True)
        self.assertEqual(x.reports, (zero.dock.date(zero.layout("AS", 8, (), True).deadline),))
        self.assertEqual((y.reports, z.reports), ((), ()))

    def test_errors(self):
        for p, bits in (("A", ""), ("AA", "1a"), ("Z", "1")):
            with self.assertRaises(ValueError):
                zero.replay(p, bits)
