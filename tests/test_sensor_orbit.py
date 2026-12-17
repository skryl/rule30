import unittest

from research.general.fork_loop import fork_loop
from research.general.sensor_orbit import sensor_orbit


class Sensor(unittest.TestCase):
    def test_both_branches(self):
        for result in fork_loop.replay([], 0, 4, range(16)):
            initial = int(result["input"] != "1111")
            self.assertEqual(result["final"], initial)
            self.assertEqual([(t, d) for t, _, d, _ in result["branches"]],
                             [(44 + 333*i, "right" if initial ^ (i & 1) else "left")
                              for i in range(4)])

    def test_gate_commands(self):
        programs = [("1", 1), ("hold", 0), ("0", 2)]
        for result in fork_loop.replay(programs, 1, 3, [0, 15]):
            self.assertEqual([b for _, b, _, _ in result["branches"]], [1]*3)

    def test_alarm(self):
        for latch, trace in enumerate(("01100000010101111100", "00000000000000111111")):
            r = sensor_orbit.replay("0100100000101010001", len(trace), latch)
            self.assertEqual(r["trace"], trace)
            self.assertEqual(r["hits"], [373*k+6 for k, q in enumerate(trace) if q == "1"])

    def test_first(self):
        for x in range(8):
            bits = f"{x:03b}"
            result = str(int(bits[0] == "1" or bits[1:] == "00"))
            self.assertEqual(sensor_orbit.replay(bits, 2)["trace"][0], result)
