from itertools import product
import unittest

from research.forward_loom_braid.cascade.forward_loom_braid_cascade import board, contact, first, replay, second, update


class TestBraidCascade(unittest.TestCase):
    def test_command(self):
        for i in range(128):
            bits = f"{i:07b}"
            trace = replay(bits, east="10001", right="110", target="01110", backend="python")
            self.assertEqual(trace.first, update(bits))
            self.assertEqual(trace.second, update(trace.first))

    def test_long(self):
        bits = "00101110100110101"*32
        trace = replay(bits, east="110101", right="1101")
        self.assertEqual(trace.first, update(bits))
        self.assertEqual(trace.second, update(trace.first))

    def test_single_input(self):
        x = board("00010")
        y = board("10010")
        self.assertEqual(x.start, -115)
        self.assertEqual(len(x.data), 130)
        self.assertEqual([x.start+i for i, (a, b) in enumerate(zip(x.data, y.data)) if a != b],
                         [0])

    def test_three_contacts(self):
        trace = replay("00010")
        self.assertEqual((trace.first, trace.second), ("011", "1"))
        self.assertEqual((first(0), first(1), first(2), second(0)),
                         ((35, -19), (48, -29), (61, -39), (65, -35)))
        for value in ("111", "001", "010"):
            probe = contact("00010", value)
            self.assertEqual((probe.before, probe.result), ("011", 0))

    def test_assignments(self):
        for prev, nxt, setting in product(range(8), range(2), range(8)):
            bits = f"{prev:03b}00010{nxt}11010"
            probe = contact(bits, f"{setting:03b}", 3, east="01", right="1110", backend="python")
            self.assertEqual(probe.result, (89 >> setting) & 1)
            self.assertEqual(probe.restored, bool(setting & 1))

    def test_resume(self):
        bits = "1001000010"+"1001101011"*24
        for uv in ("00", "01", "10", "11"):
            probe = contact(bits, uv+"1", 5, east="1011")
            self.assertTrue(probe.restored)
            self.assertEqual(probe.result, int(uv == "01"))

    def test_short(self):
        self.assertEqual(replay("1").first, "")
        self.assertEqual(replay("011").first, "1")
        self.assertEqual(replay("0111").second, "")


if __name__ == "__main__":
    unittest.main()
