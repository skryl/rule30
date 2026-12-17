import unittest

from research.general.beat_reach.beat_reach import check, excluded
from research.coupler.beat.coupler_beat import pin, prepare


class ReachTests(unittest.TestCase):
    def test_backward(self):
        self.assertTrue(excluded())

    def test_expanding(self):
        self.assertEqual(check(prepare(), 45)[1:], (None, None))
        for d, result in [(3, ((2, 2, 0), 8)), (83, ((77, 52, 5), 208)),
                          (513, ((495, 327, 33), 1312))]:
            self.assertEqual(check(pin(d), 45)[1:], result)

    def test_continuations(self):
        for v in range(16):
            z = prepare("1"+format(v, "04b"), tail="011100")
            self.assertEqual(check(z, 6)[1:], check(z, 6, "python")[1:])
