import unittest

from research.drum.east_connect.drum_east_connect import install, replay


class DrumEastConnectTests(unittest.TestCase):
    def test_single_physical_bit(self):
        a, b = (install(1, bit, 2, ((1, 1), (0, 0))) for bit in (0, 1))
        self.assertEqual(a.start, b.start)
        self.assertEqual(a.start+len(a.data), 216)
        self.assertEqual([i for i in range(a.start, 216) if a[i] != b[i]], [209])
        self.assertEqual((a[209], b[209]), (0, 1))

    def test_repetition_and_causality(self):
        for m in (0, 3):
            for bit in (0, 1):
                _, launch, pin, branches = replay(m, bit, 2, ((1, 0),)*3)
                self.assertEqual(launch, (348+390*m, 50-180*m))
                self.assertEqual(pin, (780+390*m, -361-180*m))
                self.assertEqual(branches[0], ((1, bit),)*4)
                self.assertEqual(branches[1], ((1, 1-bit),)*4)

    def test_carry_control(self):
        policy = ((1, 1), (0, 1), (0, 0), (1, 0))
        _, _, _, (ordinary, changed) = replay(1, 1, 2, policy, right="0011")
        self.assertEqual(ordinary, ((1, 1), (0, 1), (1, 1), (1, 0), (1, 0)))
        self.assertEqual(changed, ((1, 0),)*5)

    def test_tails_and_backend(self):
        args = (0, 0, 2, ((1, 1),))
        self.assertEqual(replay(*args)[1:], replay(*args, "python", "10", "1101")[1:])

    def test_bad_inputs(self):
        for m, bit in ((-1, 0), (3, 2)):
            with self.assertRaises(ValueError):
                install(m, bit, 2, ((1, 1),))
