"""Check all previous contacts and both single-site diagnostics."""
from unittest import TestCase

from research.compass_queue.flare_relay.compass_queue_flare_relay import tape
from research.forward_loom.memory.forward_loom_memory import encode, replay
from research.forward_loom.valve import forward_loom_valve as valve


class TestForwardLoomMemory(TestCase):
    def test_layout(self):
        old = valve.encode(tape(0, 1))
        new = encode(tape(0, 1))
        self.assertEqual((old.left, old.right, old.start, len(old.data)),
                         (new.left, new.right, new.start, len(new.data)))
        self.assertEqual(old.data[9-old.start:], new.data[9-new.start:])
        self.assertNotEqual(old.data, new.data)

    def test_pulses(self):
        for m in (0, 1, 2):
            t = 3*(m+1)
            a = replay(tape(m, 0))
            b = replay(tape(m, 1))
            for v in (a, b):
                self.assertEqual((v.earlier, v.contact), (19*t-11, 209*t-121))
            self.assertEqual((a.prior_sample, a.after_edit, a.first_alarm), ("000", "001", None))
            self.assertEqual((b.prior_sample, b.after_edit, b.first_alarm),
                             ("001", "011", 179+209*t))

    def test_interventions(self):
        for m in (0, 1):
            a = replay(tape(m, 1), "promotion", "python")
            b = replay(tape(m, 1), "memory")
            self.assertEqual((a.prior_sample, a.before_edit), ("000", "001"))
            self.assertEqual((b.prior_sample, b.before_edit), ("001", "011"))
            for v in (a, b):
                self.assertEqual((v.after_edit, v.first_alarm), ("001", None))

    def test_domain(self):
        for w, d in (("", None), ("0101", None), (tape(0, 0), "memory"), (tape(1, 1), "bad")):
            with self.assertRaises(ValueError):
                replay(w, d)
