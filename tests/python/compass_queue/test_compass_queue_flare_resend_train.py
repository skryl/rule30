import unittest

from research.compass_queue.flare_resend_train.compass_queue_flare_resend_train import install, phases, replay


class PacketTrain(unittest.TestCase):
    def test_phases(self):
        self.assertEqual(phases(), (7, 9))
        self.assertEqual([t % 11 for t in (84, 128, 216, 238, 317)], [7, 7, 7, 7, 9])

    def test_literal(self):
        x, y = install(0, "0"), install(0, "1")
        self.assertEqual([i for i in range(-143, 180) if x[i] != y[i]], [30])
        self.assertEqual(x.left, y.left)
        self.assertEqual(x.right, y.right)

    def test_generated(self):
        for n in (0, 1, 13):
            low, high = replay(n, "0"), replay(n, "1")
            self.assertEqual(low.taps_before_edits, ("0", "0", "0"))
            self.assertEqual(high.taps_before_edits, ("1", "1", "1"))
            self.assertEqual(low.packets_through_317, ())
            self.assertIsNone(low.first_00_end)
            self.assertEqual(high.packets_through_317, (84, 128, 216, 238, 317))
            self.assertEqual(high.first_00_end, 347+26*n)

    def test_edits(self):
        for n in (0, 13):
            early = replay(n, "1", edit="early")
            late = replay(n, "1", edit="late")
            self.assertEqual(early.taps_before_edits, ("1", "1", "0"))
            self.assertEqual(early.packets_through_317, (84,))
            self.assertEqual(late.packets_through_317, (84, 128, 216, 238))
            self.assertEqual(early.first_00_end, 666+26*n)
            self.assertEqual(late.first_00_end, 468+26*n)

    def test_reference(self):
        for edit, hit in ((None, 348), ("early", 667), ("late", 469)):
            result = replay(0, "1", edit=edit, backend="python")
            self.assertEqual(result.first_spatial, hit)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(0, "0", edit="late")
        with self.assertRaises(ValueError):
            replay(0, "1", edit="third")
        with self.assertRaises(ValueError):
            install(0, "01")
