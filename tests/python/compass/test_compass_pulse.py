from itertools import product
from unittest import TestCase

from research.compass.pulse.compass_pulse import Job, choose, forward, panel, replay
from research.general.orbits.orbits import cone, sample
from research.general.rule30.rule30 import Row, words


class TestCompassPulse(TestCase):
    def test_panel(self):
        for word in words(8):
            p = panel(word)
            self.assertEqual(p & 3, 0)
            self.assertEqual(p >> (2*len(word)+2), 0)
            for k, c in enumerate(word, 1):
                self.assertEqual((p >> (2*k)) & 3, int(c)*(1 if k % 2 else 3))

    def test_exhaustive(self):
        for word, old in product(words(7), range(2)):
            q = Job(word, choose(word), 1)
            row, ref = q.prepare(old, "python")
            self.assertEqual(row[q.source], 1)
            self.assertEqual(cone(row, row.start, q.source), cone(ref, row.start, q.source))
            r = q.tap(0)
            for i, c in enumerate(word, 1):
                self.assertEqual(row[q.source-2*i], int(c))
                self.assertEqual(row[q.source-2*i-1], int(c)*(1-i % 2))
            read = q.K
            write = read+q.crossing(0)
            windows = [(read, read+r, q.flag+2-r), (write, write+r, 1)]
            _, (initial, result) = sample(row, windows, "python")
            _, (absent, base) = sample(ref, windows, "python")
            self.assertEqual(initial, str(1-old)+"0"*(q.flag-r-1)+str(q.enabled)*2)
            self.assertEqual(absent, str(1-old)+"0"*(q.flag-r+1))
            self.assertEqual(base, str(1-old))
            self.assertEqual(result, str(1 ^ old ^ q.enabled))

    def test_prepare(self):
        for word in ("", "0", "1", "01", "00"):
            q = Job.encoded(word, 3)
            self.assertEqual(q.width, 3)
            self.assertEqual(q.index, 2*q.K+1)
            self.assertEqual(q.prepare(3, "python"), q.prepare(3))
            row, _ = q.prepare(3)
            self.assertEqual((row.left, row.right), ("0", "0"))
            expected = forward(1, q.phase(3)+q.offset)
            self.assertEqual(int(row.data, 2) == expected, bool(q.enabled))
            _, (decision,) = replay(q, 3, 0)
            self.assertEqual(decision.value, 3)

    def test_all_launches(self):
        for word in ("0", "000", "00000"):
            q = Job(word, choose(word), 1)
            self.assertIn(q.crossing(0), (1, 2))
            old, _ = q.prepare(3)
            new, _ = q.prepare(4)
            _, (raw,) = sample(old, [(q.period, q.period+new.start, len(new.data))])
            self.assertEqual(raw, new.data)
            _, records = replay(q, 3, 35, precision=6)
            self.assertEqual([d.value for d in records], list(range(3, 39)))
            self.assertEqual(records[28].writes, "111110")
            self.assertEqual(records[28].raw, "000001")

    def test_idle(self):
        for q in (Job("1", 5, 2), Job("01", 6, 1)):
            self.assertEqual(q.period, 32768)
            _, records = replay(q, 3, 1)
            self.assertEqual(len(records), 2)
            self.assertEqual(records[1].value, 3 % (1 << q.width))
            self.assertEqual(records[0].raw, records[1].raw)
            self.assertEqual(records[0].writes, records[1].raw)
            self.assertEqual(records[0].flags, "00")
            row, _ = q.prepare(3)
            _, (data,) = sample(row, [(q.period, q.period+q.floor, 1-q.floor)])
            self.assertEqual(data, cone(row, q.floor, 1))

    def test_causal(self):
        # Change the flag pair only on a copy of the decision. Separately
        # change the actual receiving bit in an otherwise ordinary replay.
        for q in (Job("0", 5, 1), Job("1", 5, 2), Job("00000", 7, 2)):
            row, _ = q.prepare(3)
            _, (data,) = sample(row, [(q.K, q.K+q.floor, 1-q.floor)])
            delta = 3 << (-q.flag-1)
            other = f"{int(data, 2) ^ delta:0{len(data)}b}"
            for j in range(2):
                r = q.tap(j)
                t = q.crossing(j)
                cell = [(t, t+r, 1)]
                _, written = sample(Row(data, q.floor), cell)
                _, edited = sample(Row(other, q.floor), cell)
                self.assertNotEqual(edited, written)
                visit = q.K+q.period*(1 << j if q.enabled else 1)
                windows = [(visit, visit+r, q.flag+2-r)]
                _, (raw,) = sample(row, windows)
                _, (flipped,) = sample(row, windows, flip=(q.K+t, q.K+t+r))
                self.assertEqual(raw[0], written[0])
                self.assertNotEqual(raw[0], flipped[0])
                self.assertEqual(raw[1:], flipped[1:])

    def test_errors(self):
        for args in (("2", 5, 1), ("000", 5, 1), ("0", 6, 0), ("0", -1, 1)):
            with self.assertRaises(ValueError):
                Job(*args)
        with self.assertRaises(ValueError):
            replay(Job("1", 5, 1), 0, 1, precision=2)
        with self.assertRaises(ValueError):
            Job.encoded("", -1)
