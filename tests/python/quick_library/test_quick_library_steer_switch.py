import unittest

from research.quick_library.steer.quick_library_steer import base
from research.quick_library.steer_switch.quick_library_steer_switch import OPS, PINS, act, home, install, replay


class Switch(unittest.TestCase):
    def test_truth_tables(self):
        for op in OPS:
            for s in (0, 1):
                with self.subTest(op=op, s=s):
                    self.assertEqual(replay([op], s, "110101", receive=False,
                                            backend="python")[1], act(op, s))

    def test_all_pins(self):
        for pin, (_, a, b) in PINS.items():
            for s in (0, 1):
                for give, want in ((a, b), (b, a)):
                    with self.subTest(pin=pin, s=s, op=give):
                        result = replay(["toggle", give, "keep", "toggle"], 1-s, "1100",
                                        edit=(1, pin), receive=False)
                        self.assertEqual(result[1:], (1-act(want, s), None))

    def test_control_independent_of_input(self):
        ops = list(OPS)*2
        a, b = [install(ops, s) for s in (0, 1)]
        j = home(len(ops))
        self.assertEqual(a.data[:j-1], b.data[:j-1])
        for i in range(-315, 1):
            self.assertEqual(a[i], base(i))
        self.assertEqual(b[j+11], 0)
        self.assertEqual(replay(ops, 1, "10110"*90, receive=False)[1], 0)

    def test_station(self):
        ops = ["keep", "erase", "toggle", "keep"]
        self.assertEqual(replay(ops, 1)[2], ("slow", 60552))
        self.assertEqual(replay(ops, 1, edit=(1, "load"))[2], ("fast", 49102))
        self.assertEqual(replay([], 0)[2][0], "fast")
        self.assertEqual(replay([], 1)[2][0], "slow")

    def test_reject(self):
        for edit in ((0, "load"), (-1, "and"), (0, "other")):
            with self.assertRaises(ValueError):
                replay(["keep"], 1, edit=edit)
