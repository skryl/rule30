"""One main lane through real pops, timing scans, returns and reports."""
import unittest

from research.compass_queue.overview.compass_queue import encode, header
from research.forward.solo import forward_solo as solo
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


class ForwardSolo(unittest.TestCase):
    def read(self, rules, word, cap):
        p = Program(rules)
        run = solo.observe(encode(p, word), len(rules), len(header(p)), cap)
        solo.validate(p, word, run)
        self.assertEqual(run.events[0].start, run.strip.p)
        for e, f in zip(run.events, run.events[1:]):
            self.assertEqual(e.finish, f.start)
        return run

    def test_empty_and_skip(self):
        for length in range(3):
            for word in words(length):
                r = self.read(("",), word, 3)
                self.assertTrue(r.events[-1].reports())
                self.assertFalse(r.pulses)
                self.assertEqual(len(r.events), len(word)+1)

    def test_append_zero(self):
        r = self.read(("0",), "1", 3)
        self.assertEqual([e.value for e in r.events], [1, 0, None])
        self.assertEqual([e.seen for e in r.events], [587, 73296, 97873])
        self.assertEqual([e.reports(0) for e in r.events], [True, False, False])
        self.assertEqual(len(r.pulses), 1)
        self.assertLess(r.pulses[0].begin, r.events[0].finish)
        self.assertTrue(any(b & 8 for b in r.pairs))

    def test_scan_is_silent(self):
        r = self.read(("1",), "1", 2)
        self.assertEqual([p.home for p in r.pulses], [69184, 556608])
        self.assertFalse(any(e.reports() for e in r.events))
        self.assertTrue(all(e.reports(0) for e in r.events))

    def test_surviving_digit(self):
        r = self.read(("0",), "10", 3)
        self.assertEqual([e.value for e in r.events], [1, 0, 0])
        self.assertEqual(len(r.pulses), 1)

    def test_two_writes(self):
        r = self.read(("01",), "1", 1)
        self.assertEqual([p.bit for p in r.pulses], [0, 1])
        self.assertEqual([p.home for p in r.pulses], [545280, 4411904])
        self.assertEqual(r.events[0].finish, r.pulses[-1].home)
        self.assertEqual((r.x, r.remainder), (0, 0))

    def test_mark(self):
        r = self.read(("1", ""), "1", 3)
        self.assertEqual([e.reports(1) for e in r.events], [False, True, False])

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast")
    def test_verified(self):
        r = self.read(("0",), "1", 3)
        self.assertTrue(solo.verify(Program(("0",)), "1", r))

    def test_dimensions(self):
        for size, d, cap in [(1, 1, 0), (2, 1, 1), (0, 1, 1), (1, 0, 1)]:
            with self.assertRaises(ValueError):
                solo.observe(None, size, d, cap)


if __name__ == "__main__":
    unittest.main()
