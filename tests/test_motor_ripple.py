import unittest

from research.motor.ripple import motor_ripple as ripple


class MotorRipple(unittest.TestCase):
    def test_input(self):
        a, b = map(ripple.line, (0, 1))
        self.assertEqual(a.left, b.left)
        self.assertEqual(a.data[:200], b.data[:200])
        self.assertEqual((a[200], b[200]), (0, 1))
        self.assertEqual(a.data[201:], b.data[201:])
        self.assertEqual(len(a.data), 430)
        for row in (a, b):
            self.assertFalse(row[430])
            self.assertTrue(all(row[i] == ripple.compass.stock(i) for i in range(-300, 0)))

    def test_unbounded_prefix(self):
        for b in (0, 1):
            self.assertEqual(ripple.plain(290, b, backend="python"), "python")
            ripple.plain(512, b)

    def test_all_phases(self):
        for t in range(10):
            ripple.plain(299, 1, edit=2600+t)
            trial = ripple.replay(0, 1, edit=820+t)
            self.assertEqual(trial.decision, 1)

    def test_diagnostic(self):
        self.assertEqual(ripple.replay(0, 0).decision, 1)
        self.assertEqual(ripple.replay(0, 1).decision, 0)
        self.assertEqual(ripple.replay(0, 1, edit=1640).decision, 1)
        self.assertEqual(ripple.replay(0, 1, edit=821, full=True).signal_tick, 342512)

    def test_guard(self):
        for args in ((0, 1), (1, -1), (1, 11)):
            with self.assertRaises(ValueError):
                ripple.plain(1, args[0], edit=args[1])
        with self.assertRaises(ValueError):
            ripple.line(2)
