import unittest

from research.double_relay_bobbin_track.post_cue.double_relay_bobbin_track_post_cue import HOP, Message, first_break, flight, listen


class CueTest(unittest.TestCase):
    def test_rules(self):
        self.assertIsNone(first_break("0"*(3*HOP)))
        masked = "0"*HOP+"11"+"0"*(HOP-2)+"1"
        self.assertIsNone(first_break(masked))
        self.assertEqual(first_break("0"*(2*HOP)+"1"), 2*HOP)
        self.assertIsNone(listen("0"*(2*HOP)+"1"))

    def test_invalid(self):
        with self.assertRaises(ValueError):
            flight(1, 1, hops=1)
        with self.assertRaises(ValueError):
            listen("0110", -1)

    def test_gate(self):
        for u in (0, 1):
            for b in (0, 1):
                with self.subTest(u=u, b=b):
                    self.assertEqual(flight(u, b, armed=14521, east="10010"),
                                     Message(143241, 165389, u & b))

    def test_both_edits(self):
        for site in (2, 4):
            self.assertEqual(flight(1, 1, edit=site), Message(143241, 165389, 0))

    def test_late(self):
        self.assertEqual(flight(1, 1, hops=3, armed=2024, retry=1),
                         Message(207601, 297893, 1))
