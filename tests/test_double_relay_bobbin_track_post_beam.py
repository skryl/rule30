"""Small exact Rule 30 checks for the generic Beam equations."""
from unittest import TestCase

from research.double_relay_bobbin_track.post_beam.double_relay_bobbin_track_post_beam import Window, edited, heard, observe


class Beam(TestCase):
    def test_public_flight(self):
        for d in (1, 2):
            for bit in (0, 1):
                w = Window(2, d, public=bit)
                words, pair = observe(w, edited(w))
                self.assertEqual(words, ["0110" if bit else "0000"] * (d+1))
                at = d if bit else w.deadline
                self.assertFalse(any(b for _, b in pair[:at]))
                self.assertEqual([b for _, b in pair[at-1:at+3]], [0, 1, 1, 0])
                self.assertEqual(heard(w, pair), bool(bit))

    def test_single_edit_and_arbitrary_east(self):
        for bit in (0, 1):
            w = Window(2, 1, public=bit)
            x = edited(w, events=((w.date, w.lag, "flip"),))
            for east in (0, 0x12, 0x3D):
                pair = observe(w, x ^ (east << (w.width-w.lag+1)))[1]
                self.assertEqual(pair[0][1], 0)
                self.assertEqual(pair[1][1], 1-bit)

    def test_earlier_by_depth(self):
        w = Window(2, 1)
        for s in range(1, 2*w.q+1):
            x = edited(w, events=((0, s, "flip"),))
            pair = observe(w, x)[1]
            self.assertEqual(next(j for j, (_, b) in enumerate(pair) if b),
                             w.deadline-s)

    def test_permanent_early_high(self):
        for k in (1, 2, 3):
            w = Window(2, 1, copy=k)
            for t, answer in ((1, False), (3, True)):
                events = [(t, 3, "clear")]
                if answer:
                    events += [(15, 5, "clear"), (41, 6, "clear"), (69, 8, "clear")]
                self.assertEqual(heard(w, observe(w, edited(w, events=events))[1]), answer)

    def test_change_any_ray_in_gap(self):
        w = Window(2, 0)
        for s in range(3, 4*w.q+3):
            x = edited(w, events=((21, s, "flip"),))
            self.assertTrue(heard(w, observe(w, x)[1]))


if __name__ == "__main__":
    import unittest
    unittest.main()
