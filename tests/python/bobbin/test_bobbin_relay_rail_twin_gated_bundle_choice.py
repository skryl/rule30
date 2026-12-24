import unittest

from research.bobbin.relay.bobbin_relay_rail_twin_gated_bundle_choice import (
    RAY, SIZE, START, Reading, State, exact, front_at, launch, observe, pair, rear_at,
)


class CounterChoiceTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = [pair(b) for b in (0, 1)]

    def test_computed_control_retained(self):
        for b, row in enumerate(self.rows):
            with self.subTest(b=b):
                expected = tuple(State(1-b, b+(1-b)*m, 1-b) for m in range(6))
                self.assertEqual(observe(row, 787, 1, 5)[1], Reading(1, b, expected))

    def test_common_exterior(self):
        low, high = self.rows
        self.assertEqual(low.left, high.left)
        self.assertEqual(len(low.left), SIZE)
        self.assertEqual(low.start, high.start)
        self.assertEqual(low.start, 1-START)
        self.assertEqual(low.data[:START+277], high.data[:START+277])

    def test_both_subtract(self):
        for b, row in enumerate(self.rows):
            # The reference at the second cut is 70 pulses instead of 69.
            s = observe(row, 787, 1, 1)[1].states[1]
            self.assertEqual((s.front, s.rear-1), (1-b, 0))

    def test_complete_positive_countdown(self):
        row = launch(0, 0, 0, 0, 0)
        s = observe(row, 619, 10, 11)[1]
        self.assertEqual(s, Reading(1, 0, (State(4, 10, 0),)*12))
        self.assertEqual([state.rear-m for m, state in enumerate(s.states)], list(range(10, -2, -1)))

    def test_underflow(self):
        row = launch(0, 0, 0, 0, 0)
        self.assertEqual(observe(row, 624, 1, 0)[1], Reading(0, None, ()))

    def test_python_reference(self):
        row, bias = exact(0, 0, 0)
        result = observe(row, bias, 0, 1, backend="python")[1]
        self.assertEqual(result, Reading(1, 1, (State(0, 0, 1), State(0, 1, 1))))
        self.assertEqual(result, observe(row, bias, 0, 1)[1])

    def test_dates(self):
        self.assertEqual(front_at(787, 0, 0), (16633, 10030))
        for m in range(3):
            for r in range(3):
                t, site = rear_at(18790, m, r)
                self.assertEqual(t, 28 + (1 << (18790+SIZE*m)) - 15*(58+11*m+r)-1)
                self.assertEqual(site, t-RAY-SIZE*m)
                self.assertEqual(rear_at(18790, m, r, marker=True), (t-14, site-14))

    def test_bounds(self):
        with self.assertRaises(ValueError):
            observe(self.rows[0], 787, -1, 0)
        with self.assertRaises(ValueError):
            front_at(0, -1, 1)
        with self.assertRaises(ValueError):
            rear_at(18790, 1, -1)
        with self.assertRaises(ValueError):
            exact(0, 1, 0)


if __name__ == "__main__":
    unittest.main()
