import unittest

from research.general.orbits.orbits import sample
from research.general.rule30.rule30 import Program, Row, words
from research.queue_dial.pin.queue_dial_pin import seed
from research.queue_dial.pin.queue_dial_pin_tone import observe, probe


class ToneTest(unittest.TestCase):
    def check(self, p, word, bound):
        log = observe(seed(word), p, bound)
        trajectory = p.states(word, bound-1)
        last = -1
        for i, (visit, (_, v)) in enumerate(zip(log, trajectory, strict=True)):
            self.assertGreater(visit.tick, last)
            self.assertEqual(visit.alarm, int(not v))
            if v:
                t, site = visit.later
                self.assertEqual((t-visit.tick, site-visit.site), (2*8**i,)*2)
                self.assertEqual(visit.data, int(v[0]))
                last = t
            else:
                self.assertIsNone(visit.later)
                self.assertIsNone(visit.data)
        return log

    def test_four(self):
        for n in range(4):
            d, lead = probe(n)
            start = 4*8**n-lead
            windows = [(t, t-d, 1) for t in (start+k*2*8**n for k in range(8))]
            self.assertEqual("".join(sample(Row("1"), windows)[1]), "11001100")

    def test_all_deletions(self):
        for w in words(3):
            log = self.check(Program(("",)), w, len(w)+2)
            self.assertEqual((log[0].tick, log[0].site), (2, -2))
            self.assertEqual(sum(v.alarm for v in log), 1)

    def test_early_and_on_time(self):
        p = Program(("01", "", ""))
        log = self.check(p, "1", 5)
        self.assertEqual([x.tick for x in log], [2, 426, 506, 2042])
        self.assertEqual([x.site for x in log], [-2, 417, 482, 2013])
        self.assertEqual(log, observe(seed("1"), p, 5, "python"))

    def test_repeat(self):
        for w in ("1", "01", "10"):
            log = self.check(Program(("1",)), w, 3)
            self.assertFalse(any(x.alarm for x in log))

    def test_off_schedule(self):
        # A continuously armed alarm at this offset would trip on a loop.
        row = seed("1")
        self.assertEqual(sample(row, [(6, 2, 1)])[1], ["1"])
        self.assertFalse(any(x.alarm for x in observe(row, Program(("1",)), 4)))

    def test_bounds(self):
        with self.assertRaises(ValueError):
            probe(-1)
        with self.assertRaises(ValueError):
            observe(seed(""), Program(("",)), -1)
        self.assertEqual(observe(seed(""), Program(("",)), 0), [])
