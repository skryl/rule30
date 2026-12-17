"""Physical cutoff, early misses and diagnostic necessity of one cell."""
from unittest import TestCase

from research.compass_queue.flare_relay import compass_queue_flare_relay as relay
from research.compass_queue.flare.compass_queue_flare import bit
from research.forward_loom.valve.forward_loom_valve import collision, delay, encode, pad, replay, west
from research.general.orbits.orbits import sample


class TestForwardLoomValve(TestCase):
    def test_layout(self):
        for m in (0, 1):
            d = delay(3*(m+1))
            a = encode(relay.tape(m, 0))
            b = encode(relay.tape(m, 1))
            self.assertEqual(a.data[:pad(d)], b.data[:pad(d)])
            for v, row in enumerate((a, b)):
                bare = relay.encode(relay.tape(m, v))
                self.assertEqual((row.left, row.right, row.start),
                                 (bare.left, bare.right, 9-pad(d)))
                self.assertEqual(row.data[pad(d):], bare.data)
                front = 11-d
                self.assertNotEqual(row.data[front-row.start], bit(38+front))
                self.assertEqual(row.data[front+1-row.start:pad(d)],
                                 "".join(bit(38+i) for i in range(front+1, 9)))

    def test_actual_contacts(self):
        for m in (0, 1, 2):
            t = 3*(m+1)
            a = replay(relay.tape(m, 0))
            b = replay(relay.tape(m, 1))
            for v in (a, b):
                self.assertEqual((v.pair_writes, v.transition, v.misses),
                                 (m+1, "10", 17+19*t))
            self.assertEqual((a.first_mark_step, a.nine, a.four), (None,)*3)
            self.assertEqual((b.first_mark_step, b.sample_pair, b.nine, b.four),
                             (t+1, 19*t-10, 179+209*t, 205+209*t))

    def test_edit(self):
        src = relay.tape(0, 1)
        bare = relay.replay(src, True)
        self.assertEqual(bare.first_alarm, 1184)
        edited = replay(src, True, backend="python")
        self.assertEqual((edited.first_mark_step, edited.nine, edited.four), (4, None, None))

    def test_coincidence(self):
        self.assertIsNone(collision(0, -1)[0])
        self.assertEqual(collision(0), (None, "000011011"))
        self.assertEqual(collision(0, 1), (806, "000010011"))
        word = relay.tape(0, 1)
        d = 806
        windows = [(d, -200, 600)]
        _, (a,) = sample(encode(word, deadline=d), windows)
        _, (b,) = sample(relay.encode(word), windows)
        self.assertEqual([i-200 for i, (x, y) in enumerate(zip(a, b)) if x != y], [11])

    def test_domain(self):
        for w in ("", "101", "0101", "1111", "101a"):
            with self.assertRaises(ValueError):
                replay(w)
        with self.assertRaises(ValueError):
            replay(relay.tape(1, 0), True)
        with self.assertRaises(ValueError):
            west(15)
        with self.assertRaises(ValueError):
            collision(0, 2)
