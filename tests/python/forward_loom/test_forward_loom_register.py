"""Register predictions, rejection of repeated pulses and physical routing."""
from unittest import TestCase

from research.compass_queue.flare.compass_queue_flare import bit
from research.forward_loom.register.forward_loom_register import LONG, OFFSETS, SEEDS, encode, replay, update


class TestForwardLoomRegister(TestCase):
    def test_full_table(self):
        # All continuations needed by the five samples and next prefix.
        edge = [int(bit(46+39*j)) for j in range(11)]
        for suffix in range(8192):
            y = 632+(suffix << 11)
            contact = []
            for c in edge:
                contact.append((y >> 13) & 1)
                y = ((y << 1) | c) ^ (y | (y >> 1))
            p = sum(contact[t] << i for i, t in enumerate(OFFSETS))
            result = update(suffix % 4, p)
            if result is None:
                self.assertEqual(y % 2048, 376)
            else:
                self.assertEqual(y % 8192, 632+2048*result)

    def test_physical_layout(self):
        for d in (95, 117, 128):
            a, b = (encode(y, d) for y in SEEDS)
            self.assertEqual((a.start, len(a.data)), (22-143*(d+1), 143*(d+1)+17))
            self.assertEqual((b.start, b.left, b.right), (a.start, a.left, a.right))
            self.assertEqual([a.start+i for i, (x, z) in enumerate(zip(a.data, b.data))
                              if x != z], [38])

    def test_repeated_input(self):
        a = replay(SEEDS[0], 128, backend="python")
        self.assertEqual(a.history, ((3, 1), (2, 10), (1, 14), (1, 12), (2, 29),
                                     (3, 7), (2, 17), (0, 29)))
        self.assertEqual((a.accepted, a.first_alarm), (7, 117))
        b = replay(SEEDS[1], 128)
        self.assertEqual(b.history, ((3, 13), (2, 11), (1, 12), (2, 17), (0, 29)))
        self.assertEqual((b.accepted, b.first_alarm), (4, 84))

    def test_actual_cutoff(self):
        for d in (84, 95, 117, 128):
            for y, t in zip(SEEDS, (117, 84)):
                self.assertEqual(replay(y, d).first_alarm, t if t < d else None)

    def test_no_deadline(self):
        a = replay(LONG)
        self.assertEqual((len(a.history), a.accepted, a.first_alarm), (966, 965, 10681))
        self.assertTrue(all(update(s, p) == t for (s, p), (t, _) in
                            zip(a.history, a.history[1:])))
        self.assertIsNone(update(*a.history[-1]))

    def test_invalid(self):
        for y, d in ((1, 95), (632, -4), (632, 94)):
            with self.assertRaises(ValueError):
                encode(y, d)
