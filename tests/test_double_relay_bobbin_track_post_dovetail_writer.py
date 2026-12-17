from unittest import TestCase

from research.compass_queue.overview.compass_queue import body
from research.double_relay_bobbin_track.post_dovetail.double_relay_bobbin_track_post_dovetail import PROGRAM, tile
from research.double_relay_bobbin_track.post_dovetail_writer.double_relay_bobbin_track_post_dovetail_writer import check, invert, restore, store
from research.general.rule30.rule30 import words


class WriterTests(TestCase):
    def test_prefix(self):
        z = store(0, 0)
        self.assertEqual(z, (1 << 1846) + (1 << 922))
        for n in range(1, 12):
            stage, board = restore(z)
            self.assertEqual(stage, n - 1)
            supply = "10" * n + board.data
            stop = len(supply) - 922
            new = store(n, stop, supply)
            self.assertEqual((z ^ new) % (1 << len(board.data)), 0)
            for east in ("", "00101", "11011001"):
                self.assertEqual(restore(new, east), (n, tile(stop, supply, east)))
            z = new

    def test_appointments(self):
        for initial in ("01", "11"):
            self.assertEqual([w for _, _, w in check(initial)],
                             [w for _, w in PROGRAM.states(initial, 3)])

    def test_all_corrections(self):
        for scale in (8, 40, 125, 1609, 64359, 64361):
            for gap in (1, scale, scale + 1, 2 * scale, 3 * scale):
                for charge in (70, 105):
                    for w in words(5):
                        if not w:
                            continue
                        t = scale * (body(w) // 2 + 2 + charge + 70 * gap)
                        hops = t - gap - 126
                        self.assertEqual(invert(scale, t + 64360 * hops), (t, hops, w))

    def test_rejections(self):
        for z in (0, 100, 1 << 1846):
            with self.assertRaises(ValueError):
                restore(z)
        with self.assertRaises(ValueError):
            store(1, 0)
        with self.assertRaises(ValueError):
            invert(8045, 101)
