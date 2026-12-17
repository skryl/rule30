import unittest

from research.track.needle import track_needle as needle
from research.track.pointer import track_pointer as pointer
from research.track.ray import track_ray as ray


class RayTests(unittest.TestCase):
    def test_false_later_pair(self):
        trace = ray.observe(needle.prepare("0", "python"), 4, "python")
        self.assertEqual(trace.scans[0].depth, 1)
        self.assertEqual(trace.rows[2][4:6], "11")

    def test_disjoint(self):
        for t in range(20):
            cells = [a-(t-a)-h for a in range(t+1) for h in range(2)]
            self.assertEqual(len(cells), len(set(cells)))

    def test_deliveries(self):
        for tape in ("0", "1", "00", "01", "10", "11"):
            row = needle.prepare(tape, "python")
            a = ray.observe(row, 200, "python", 2)
            b = ray.observe(row, 200, "python", 64)
            self.assertEqual(a.scans, b.scans)
            _, wanted = needle.observe(row, 200, "python")
            self.assertEqual([a.tip-s.depth for s in a.scans], wanted)
            age = 1+needle.body(tape)
            ready = -1
            for t, (d, r) in enumerate(a.scans):
                ready = max(ready, t+d//2)
                self.assertEqual(r, ready)
                self.assertLessEqual(r, age+2*t)

    def test_examples(self):
        for tape in ("0", "1", "01", "11"):
            for rules in (("", "1"), ("0", "10")):
                a = ray.replay(tape, rules, 440, "python")
                b = pointer.replay(tape, rules, 440, "python")
                self.assertEqual(a.completed, b.completions)
                self.assertEqual(a.halt, b.halt)
                for k, (first, last) in enumerate(a.pairs):
                    self.assertEqual(first.bit, 1-last.bit)
                    self.assertEqual(first.output, 1-last.output)
                    self.assertEqual(last.start-first.start, 2 << (3*k))
                    self.assertLessEqual(first.flight, last.start-first.start)

    @unittest.skipUnless(ray.EXE.is_file(), "make orbit_fast")
    def test_generated(self):
        for tape in ("01", "11"):
            a = ray.replay(tape, ("0", "10"), 33000)
            b = ray.replay(tape, ("0", "10"), 33000, "scalar")
            self.assertEqual(a[1:], b[1:])
            self.assertEqual(a.largest, 40)
            first, last = a.pairs[2]
            self.assertEqual((first.depth, first.flight), (17, 8))
            if tape == "01":
                self.assertEqual((first.start, first.output), (2507, 1))
                self.assertEqual((last.start, last.output), (2635, 0))
                self.assertEqual((a.halt, a.available), (32715, 32735))
            else:
                self.assertEqual((first.start, first.output), (19785, 0))
                self.assertEqual((last.start, last.output), (19913, 1))
                self.assertIsNone(a.halt)


if __name__ == "__main__":
    unittest.main()
