import unittest

from research.motor.landing import motor_landing as gate


class RemoteLanding(unittest.TestCase):
    def test_layout(self):
        for n in (0, 1, 2, 113):
            ticks, ray, site = gate.layout(n)
            self.assertEqual(ticks, 808+1010*n)
            self.assertEqual(site-ray, 750+909*n)
            self.assertGreater(ray+ticks-36, 43*ticks+11)
            self.assertEqual((ray-24*ticks-36) % 137, 0)
        for args in ((-1, 0, 0, ""), (0, 2, 1, ""), (0, 1, 2, ""), (0, 1, 1, "x")):
            with self.assertRaises(ValueError):
                gate.launch(*args)

    def test_launch_difference(self):
        _, ray, site = gate.layout(0)
        first = gate.launch(0, 0, 0, "1011")
        second = gate.launch(0, 0, 1, "1011")
        self.assertEqual(first.data[:site], second.data[:site])
        self.assertEqual(first.data[site:], "01011")
        self.assertEqual(second.data[site:], "11011")
        third = gate.launch(0, 1, 0, "000")
        self.assertEqual(first.data[:site-18], third.data[:site-18])
        self.assertNotEqual(first.data[site-18:site], third.data[site-18:site])
        self.assertEqual(first.data[:ray+1], gate.base(0))

    def test_station(self):
        for invert in (0, 1):
            for b in (0, 1):
                result = gate.replay(0, invert, b, "1011001101"*87)
                self.assertEqual(result.target, 34895)
                self.assertEqual(result.decision, invert ^ b)
                self.assertEqual(result.signal_tick, 120135 if invert ^ b else None)

    def test_upper_continuations(self):
        for n, invert, bit, wake in ((1, 0, 1, "1"*8000), (1, 1, 1, "110"*6000)):
            result = gate.replay(n, invert, bit, wake, full=False)
            self.assertEqual(result.decision, invert ^ bit)
            self.assertEqual(result.target, 78229)

    def test_reference(self):
        for b in (0, 1):
            test = gate.replay(0, 1, b, "100011", backend="python", full=False)
            self.assertEqual(test.decision, 1-b)
            self.assertEqual(test.through, 819)
