import unittest

from research.compass_queue.flare_resend_drain.compass_queue_flare_resend_drain import commands, install, replay


class Drain(unittest.TestCase):
    def test_words(self):
        for n in (0, 1, 13):
            x, y = install(n, "010"), install(n, "011")
            self.assertEqual(x.start, 9+13*n)
            self.assertEqual([i for i in range(-143, 410) if x[i] != y[i]], [29+13*n])
            self.assertEqual(x.left, y.left)
            self.assertEqual(x.right, y.right)

    def test_commands(self):
        self.assertEqual(commands("010"), ((0, 0, "010"), (3, 1, "10"), (21, 0, "00"),
                                           (33, 1, "0"), (57, 0, "")))
        live = commands("011")
        self.assertEqual(live[2][1:], live[4][1:])
        self.assertEqual(live[2][1:], (0, "10"))
        self.assertEqual([t for t, _, _ in live], [0, 3, 21, 153, 177])

    def test_miss_then_catch(self):
        for n in (0, 1, 13):
            hit, live = replay(n, "010"), replay(n, "011")
            self.assertEqual(hit.packets_through_273, (227, 273))
            self.assertEqual([t % 11 for t in hit.packets_through_273], [7, 9])
            self.assertEqual(hit.catch, 273)
            self.assertEqual(hit.first_00_end, 303+26*n)
            self.assertEqual(hit.first_spatial, 304+26*n)
            self.assertEqual(live.packets_through_273, ())
            self.assertIsNone(live.first_00_end)

    def test_cuts(self):
        for edit, bits, packets, arrival in (
                ("writer", "1011", (194, 260), 326),
                ("pending", "1010", (), 2350),
                ("reread", "1001", (260,), 601),
                ("empty", "1000", (227,), 601)):
            r = replay(2, "010", edit=edit)
            self.assertEqual(r.taps_before_edits, bits)
            self.assertEqual(r.packets_through_273, packets)
            self.assertEqual(r.first_spatial, arrival+52)

    def test_reference(self):
        self.assertEqual(replay(0, "010", backend="python").first_00_end, 303)
        self.assertIsNone(replay(0, "011", backend="python").first_00_end)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(0, "011", edit="reread")
        with self.assertRaises(ValueError):
            replay(0, "010", edit="invalid")
        with self.assertRaises(ValueError):
            install(0, "10")
