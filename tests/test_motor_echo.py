import unittest

from research.motor.echo import motor_echo as echo


class CounterEcho(unittest.TestCase):
    def test_layout(self):
        for q in (0, 1, 3, 71):
            plan = echo.grow(q)
            n = 9*q+2
            self.assertEqual(plan.ticks, 820*n+2020*q+671)
            self.assertEqual(plan.address, plan.start+200+82*n)
            if q:
                self.assertGreaterEqual(plan.address-plan.start-430, 672)
            self.assertEqual((plan.ray-24*plan.ticks-36) % 137, 0)
        for args in (("1x", 0), ("", -1)):
            with self.assertRaises(ValueError):
                echo.Plan(*args)
        with self.assertRaises(ValueError):
            echo.replay(echo.grow(0), 0)
        with self.assertRaises(ValueError):
            echo.diagnostic(echo.grow(0), 1)

    def test_timeline_inverse(self):
        for clock in ([2], [0, 3, 1, 2], list(range(4))*43):
            ray = echo.landing.anchor(len(clock))
            self.assertEqual(echo.prelude(ray, clock), echo.landing.prelude(ray, clock))

    def test_zero_branch(self):
        for word in ("", "1", "01", "11"):
            plan = echo.Plan(word)
            for c in (0, 1, 7):
                result = echo.replay(plan, c, backend="python")
                self.assertEqual(result.decision, (c == 0) ^ (word.count("1") % 2))

    def test_single_input(self):
        plan = echo.grow(0)
        a = echo.launch(plan, 1)
        b = echo.launch(plan, 2)
        i = plan.start+200
        self.assertEqual(a.data[:i], b.data[:i])
        self.assertEqual((a[i], b[i]), (0, 1))
        self.assertEqual(a.data[i+1:], b.data[i+1:])
        self.assertEqual(len(a.data), i+230)
        u, j = plan.write_time, plan.address
        windows = [(u, 0, j+1)]
        x = echo.orbits.sample(a, windows, "python")[1][0]
        y = echo.orbits.sample(b, windows, "python")[1][0]
        self.assertEqual(x[:-1], y[:-1])
        self.assertEqual((x[-1], y[-1]), ("0", "1"))

    def test_comparison(self):
        plan = echo.Plan("", 0)
        for c in (3, 4, 51):
            result = echo.replay(plan, c, backend="python")
            self.assertEqual(result.decision, c == 3)

    def test_station(self):
        plan = echo.grow(0)
        yes = echo.replay(plan, 1, full=True)
        no = echo.replay(plan, 2, full=True)
        self.assertEqual(yes.signal_tick, 342512)
        self.assertIsNone(no.signal_tick)
        self.assertEqual(no.decision, 0)
        self.assertEqual(echo.diagnostic(plan, 2).decision, 1)
