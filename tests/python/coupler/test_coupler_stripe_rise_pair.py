"""One passive probe and one stored mark at a time."""

from itertools import product
import unittest

from research.coupler.stripe_select import coupler_stripe_rise_pair as pair


class Pair(unittest.TestCase):
    def test_ordering(self):
        for first, second in product(range(15, 31), repeat=2):
            def scan(d):
                # A synthetic miss on each side of each possible pair.
                return ["11"]*((d+1)//2)+["10" if d % 2 else "01"]+["11"]*10
            [entry] = pair.observe({pair.PERIOD: scan(first), 2*pair.PERIOD: scan(second)})
            self.assertEqual(entry.marker, first)
            expected = "first" if first > second else "second" if second > first else "tie"
            self.assertEqual(entry.verdict, expected)
            self.assertEqual(entry.reply, 2*pair.PERIOD+3*((first+1)//2))
            clock = {"first": 5, "second": 6}.get(expected)
            self.assertEqual(entry.restart, None if clock is None else clock*pair.PERIOD)

    def test_finite_control(self):
        for width in range(2, 42, 2):
            meet, elapsed = pair.double(width)
            fast = slow = 0
            phase = None
            for tick in range(1, meet+1):
                slow += 1
                if phase is None:
                    fast += 2
                    if fast == width:
                        phase = 0
                else:
                    fast += int(phase != 2)
                    phase = (phase+1) % 3
                self.assertEqual(fast == slow, tick == meet)
            self.assertEqual((slow, elapsed), (2*width, 4*width))
            for delay in range(20*width):
                for odd in (True, False):
                    beat = pair.wait(width, delay, odd)
                    self.assertEqual(beat % (2*width), 0)
                    self.assertEqual((beat//(2*width)) % 2, int(odd))
                    self.assertLess(delay, beat)
                    self.assertLessEqual(beat-4*width, delay)

    def test_late_reply(self):
        # Deliberately synthetic probe routes to exercise both missed beats.
        n = pair.PERIOD
        left = ["11"]*(n+1)+["00"]
        right = ["11"]*len(left)
        [r] = pair.observe({n: left, 6*n: right})
        self.assertEqual(r.second, 6*n)
        self.assertEqual(r.verdict, "second")
        self.assertEqual(r.restart, 12*n)
        self.assertGreater(r.restart, r.reply)

    def test_input(self):
        with self.assertRaises(ValueError):
            pair.wait(0, 1, True)
        with self.assertRaises(ValueError):
            pair.double(7)
        with self.assertRaises(AssertionError):
            pair.observe({pair.PERIOD: ["11"]*10})
        with self.assertRaises(AssertionError):
            pair.observe({pair.PERIOD: ["11"]*8+["00"], 2*pair.PERIOD: ["11"]*8})

    def test_real_marker(self):
        route = pair.predict(pair.patch(17), 8, 18)
        self.assertEqual([(r.marker, r.verdict) for r in route], [(15, "second"), (17, "tie")])
        self.assertEqual(route[-1].reply, 1048603)
