import unittest

from research.compass_bell.seven_harbor import compass_bell_aperture_seven_harbor as harbor
from research.compass_bell.seven_quay import compass_bell_aperture_seven_quay as quay
from research.compass_bell.seven_well import compass_bell_aperture_seven_well as well


class EasternWord(unittest.TestCase):
    def test_direct_prefix(self):
        frame, width = quay.prepare(0, 1)
        self.assertEqual(width, 15)
        self.assertEqual(quay.direct(frame), quay.advance(frame, timed=True))
        for t in range(30):
            if t in (12, 14, 27):
                short = frame._replace(k=len(frame.data).bit_length())
                for e in (False, True):
                    self.assertEqual(quay.direct(short, e), quay.advance(short, e, True))
            frame = quay.advance(frame)[0]

    def test_every_site(self):
        for m, b in ((0, 1), (3, 0), (15, 1)):
            frame, width = quay.prepare(m, b)
            horizon = width + 75
            lead = 15*m+6
            start, cells = harbor.encode(lead, b)
            x = int("".join(map(str, cells[::-1])), 2)
            for t in range(horizon):
                tail = frame.data[t+width:]
                self.assertEqual(x >> -start, sum((a & 1) << i for i, a in enumerate(tail)))
                self.assertEqual(tail[0] >> 1, 1)
                self.assertEqual(tail[3] >> 1, 1)
                x = (x << 1) ^ (x | (x >> 1))
                edit = t == width+12 or t == width+57
                if edit:
                    x ^= 1 << (3-start)
                frame = quay.advance(frame, edit)[0]

    def test_all_visits(self):
        for m in (0, 1, 12, 35):
            for b in (0, 1):
                mask = "0000110101"
                trace = harbor.replay(mask, bit=b, delay=15*m+6)
                pulses = quay.replay(m, b, mask)
                self.assertEqual(tuple(p.phase for p in pulses), (0,)*(m+1)+trace.probes)
                self.assertEqual(tuple(15*i+13 for i, p in enumerate(pulses) if p.phase),
                                 trace.reports)

    def test_raw_timing(self):
        a, b, c = quay.replay(0, 1, "10", True)
        self.assertEqual(a.index, 286159093760540000)
        self.assertEqual(b.index, 306957076248038561367100001)
        self.assertEqual((a.phase, b.phase, c.phase), (0, 1, 1))
        self.assertEqual(b.next_appended_digit, 2)
        for pulse in (a, b, c):
            self.assertEqual(pulse.index % well.PHASES, pulse.phase)


if __name__ == "__main__":
    unittest.main()
