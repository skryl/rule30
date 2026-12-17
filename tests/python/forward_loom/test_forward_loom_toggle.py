"""Check the alternating pulse and first ordinary detector word."""
from unittest import TestCase

from research.compass_queue.flare_relay import compass_queue_flare_relay as relay
from research.forward_loom.toggle.forward_loom_toggle import PERIOD, due, encode, replay, west


class TestForwardLoomToggle(TestCase):
    def test_independent_sides(self):
        for b in (0, 1):
            w = relay.tape(0, b)
            x = relay.encode(w)
            for j in (0, 1, 3):
                y = encode(w, j, 1)
                self.assertEqual((y.left, y.right), (x.left, x.right))
                self.assertEqual(y.start, 9-len(west(due(3, 1))))
                self.assertEqual(y.data, west(due(3, 1))+PERIOD*j+x.data)

    def test_square(self):
        for j in range(3):
            for k in range(3):
                x = replay(relay.tape(0, 1), j, k)
                self.assertEqual(x.first_alarm, 832+286*j if j < k or (j == k and j%2 == 0) else None)
                self.assertEqual(x.changes, 24+11*min(j, k))
                y = replay(relay.tape(0, 0), j, k)
                self.assertEqual((y.first_alarm, y.contact), (None, "010010110101"))

    def test_coincidence(self):
        for j in (0, 1, 2):
            w = relay.tape(0, 1)
            q = replay(w, j, j, backend="python")
            f = replay(w, j, j, "tag")
            self.assertEqual(q.contact, f.contact)
            self.assertEqual(q.contact[:8], "01001000")
            self.assertEqual(q.contact[8:10], "01" if j%2 else "11")
            self.assertEqual(f.first_alarm, 832+286*j if j%2 else None)
            p = replay(w, j, j, "head")
            self.assertEqual((p.contact, p.first_alarm), ("010010110101", None))

    def test_depth(self):
        y = replay(relay.tape(1, 1), 0, 0)
        self.assertEqual((y.changes, y.command, y.first_alarm), (48, 1443, 1459))

    def test_domain(self):
        for w, j, k, e in (("", 0, 0, None), ("0101", 0, 1, None), ("1010", -1, 0, None),
                           ("0011", 1, 1, "tag"), ("1010", 1, 2, "head"), ("1010", 1, 1, "x")):
            with self.assertRaises(ValueError):
                replay(w, j, k, e)
