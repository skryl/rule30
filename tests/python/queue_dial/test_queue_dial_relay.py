import unittest

from research.general.orbits.orbits import sample
from research.queue_dial.overview.queue_dial import install
from research.queue_dial.relay.queue_dial_relay import PACKET, check, cold, hot


class DialRelayTest(unittest.TestCase):
    def test_westward(self):
        self.assertEqual(check(0, "python"), ("python", -164, 539, 540))
        for n in (0, 1, 13, 57):
            self.assertEqual(check(n)[1:], (-164-41*n, 539+129*n, 540+129*n))
        with self.assertRaises(ValueError):
            check(-1)

    def test_certificates(self):
        self.assertEqual(hot()[0], (53, 0x31de7ede719c, [0]))
        self.assertEqual(len(hot()), 47)
        self.assertEqual(cold()[0], (5, 24, [0]))
        self.assertEqual(len(cold()), 9)

    def test_widths(self):
        # Change higher cells after sampling the contact on separate copies.
        windows = [(17+t, -41, 17) for t in range(513)]

        def first(word, sites):
            _, rows = sample(install(word, True), windows, "python", flips=[(17, i) for i in sites])
            return next(((t, int(x[1:][::-1], 2))
                         for t, x in enumerate(rows) if x.startswith("01")), None)

        self.assertEqual(first("1", []), (135, PACKET))
        self.assertEqual(first("1", [19, 22, 29]), (135, PACKET))
        self.assertIsNone(first("1", [18]))
        self.assertIsNone(first("10", []))
        self.assertIsNone(first("10", [12, 13, 18, 21]))
        self.assertEqual(first("10", [11, 14, 17]), (161, PACKET))
