import unittest

from research.compass_queue.flare_resend_rise.compass_queue_flare_resend_rise import check, install, neutral, replay


class Rise(unittest.TestCase):
    def test_forward(self):
        self.assertEqual(check(), {9: 8032, 20: 2830, 29: 3809, 31: 1252, 40: 1773,
                                   42: 405, 53: 197, 64: 92, 75: 0})

    def test_status(self):
        self.assertFalse(neutral(0x45A))
        self.assertFalse(neutral(0x25A | 3 << 10))
        self.assertTrue(neutral(0x25A | 7 << 10))

    def test_packets(self):
        for n in (0, 1, 13):
            r = replay(n)
            self.assertEqual(r.new_entrance, 22+13*n)
            self.assertEqual(r.packet_completions, (102, 146, 190, 236))
            self.assertEqual(r.first_lower, r.first_upper+26)
            self.assertEqual(r.first_00_end, 292+26*n)

    def test_reference(self):
        self.assertEqual(replay(3, "python").first_spatial, 371)
        with self.assertRaises(ValueError):
            install(-1)
