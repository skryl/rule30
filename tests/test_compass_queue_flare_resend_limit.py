import unittest

from research.compass_queue.flare_resend_limit.compass_queue_flare_resend_limit import check, install, replay


class TwoMisses(unittest.TestCase):
    def test_prefixes(self):
        self.assertEqual(check(), (757, 256, 0))

    def test_consecutive(self):
        result = replay(0, "early")
        self.assertEqual(result.contacts, (9, 20, 31))
        self.assertEqual(result.catch, 31)
        self.assertEqual(result.first_00_end, 61)

    def test_pair(self):
        x, y = install(0, "0"), install(0, "1")
        self.assertEqual([i for i in range(-143, 180) if x[i] != y[i]], [31])
        for n in (0, 1, 13):
            zero = replay(n, "0")
            self.assertEqual(zero.contacts, (9,))
            self.assertIsNone(zero.first_00_end)
            live = replay(n, "1")
            self.assertEqual(live.contacts, (9, 20, 702))
            self.assertEqual(live.first_00_end, 732+26*n)
            changed = replay(n, "1", edit=True)
            self.assertEqual(changed.contacts, (9, 20, 2110))
            self.assertEqual(changed.first_00_end, 2140+26*n)

    def test_reference(self):
        self.assertEqual(replay(0, "1", backend="python").first_spatial, 733)
        self.assertEqual(replay(0, "1", edit=True, backend="python").first_spatial, 2141)

    def test_invalid(self):
        with self.assertRaises(ValueError):
            replay(-1, "0")
        with self.assertRaises(ValueError):
            replay(0, "early", edit=True)
        with self.assertRaises(ValueError):
            install(0, "2")
