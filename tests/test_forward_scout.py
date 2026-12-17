"""Flight, coincidence, and commands on the ordinary Queue installation."""
import unittest

from research.compass_queue.overview.compass_queue import encode, header
from research.forward.local import forward_local as local
from research.forward.scout import forward_scout as scout
from research.general.orbits.orbits import EXE
from research.general.rule30.rule30 import Program, words


class ForwardScout(unittest.TestCase):
    def test_contact(self):
        for pair in range(4):
            for left in (False, True):
                self.assertEqual(scout.decide(left, False, pair), (pair == 2, False))
                self.assertEqual(scout.decide(left, True, pair),
                                 (False, pair == 2 or (not left and pair == 3)))

    def read(self, rules, word, cap):
        p = Program(rules)
        args = (encode(p, word), len(rules), len(header(p)), cap)
        trial = scout.observe(*args)
        local.validate(p, word, trial)
        old = local.observe(*args)
        self.assertEqual(trial.events, old.events)
        self.assertEqual(trial.bells, old.bells)
        self.assertEqual(trial.tail, old.tail)
        self.assertEqual(trial.front_signals, old.front_signals)
        self.assertEqual(trial.rear_signals, old.rear_signals)
        self.assertTrue(trial.scouts)
        return trial

    def test_silent_and_empty(self):
        for length in range(3):
            for word in words(length):
                s = self.read(("",), word, 3)
                self.assertTrue(s.events[-1].reports(None))

    def test_one_scout_at_a_time(self):
        # Unit test of the scheduler alone. A synthetic 01 corridor
        # crosses a strobe. The episode is discarded before the next.
        class Strip:
            p = 32
            bottom = -100
            bits = 0
            tick = 0

        s = Strip()
        log = []
        lane = scout.Lane(s, log)
        lane.ray = -83
        for t in range(105):
            s.tick = t
            source = 0 if t < 64 else 64
            q = -3-2*(t-source)
            s.bits = 2 << (q-s.bottom) if t < 35 or t >= 64 else 0
            self.assertEqual(lane.visit(True), t == 104)
        self.assertEqual([t for t, x, _ in log if x-t == -3], [0, 64])
        self.assertEqual(len(log), 36+41)

    def test_generated_zero(self):
        s = self.read(("0",), "1", 3)
        self.assertEqual([e.value for e in s.events], [1, 0, None])
        self.assertEqual([e.seen for e in s.events], [8779, 73296, 97873])

    def test_generated_mark(self):
        s = self.read(("1", ""), "1", 3)
        self.assertEqual([e.reports(1) for e in s.events], [False, True, False])

    @unittest.skipUnless(EXE.is_file(), "make orbit_fast")
    def test_direct(self):
        p = Program(("0",))
        s = scout.observe(encode(p, "1"), 1, len(header(p)), 3)
        self.assertTrue(scout.verify(p, "1", s))

    def test_bound(self):
        with self.assertRaises(ValueError):
            scout.observe(None, 1, 1, 0)


if __name__ == "__main__":
    unittest.main()
