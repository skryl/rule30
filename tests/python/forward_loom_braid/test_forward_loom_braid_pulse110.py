from itertools import product
import unittest

from research.forward_loom_braid.pulse110.forward_loom_braid_pulse110 import board, replay


class TestBraidPulse110(unittest.TestCase):
    def test_steady(self):
        x = replay("0"*128, right="11010", target="100111", east="010011")
        self.assertEqual(x.stations, ("111", "000", "010", "001")*32+("111",))
        self.assertEqual(x.beats, "10"*64+"1")
        self.assertEqual(x.alarms, ())

    def test_armed_and_inert(self):
        for i in range(12):
            x = replay("0"*i+"1"+"0"*(11-i))
            self.assertEqual(x.alarms, (18*i,) if i % 4 == 1 else ())

    def test_all_short_programs(self):
        for k in range(64):
            program = f"{k:06b}"
            x = replay(program, target="101", right="00101", backend="python")
            self.assertEqual(x.alarms, tuple(18*i for i, v in enumerate(program)
                                             if v == "1" and x.stations[i] == "000"))

    def test_wires(self):
        p = "0"*64
        x = replay(p)
        for i in (0, 4, 28, 60):
            for choice in ("0--", "-0-", "--0"):
                y = replay(p, replace={i: choice})
                self.assertEqual(y.stations[i+1][2], "1")
                self.assertTrue(all(a != b for a, b in
                                    zip(x.stations[i+1:], y.stations[i+1:])))

    def test_all_substitutions(self):
        for mode, original, assigned in product("01", range(8), range(8)):
            s, r = f"{original:03b}", f"{assigned:03b}"
            p = mode+"0110"
            x = replay(p, start=s, replace={0: r}, target="010100", east="011")
            y = replay(p, start=r, target="010100", east="011")
            self.assertEqual(x.stations[1:], y.stations[1:])
            if mode == "0":
                self.assertEqual(int(x.stations[1][2]), 110 >> assigned & 1)

    def test_layout(self):
        x, y = (board("0101", start=s) for s in ("111", "000"))
        self.assertEqual(x.start, -108)
        self.assertEqual([x.start+i for i, (a, b) in enumerate(zip(x.data, y.data)) if a != b],
                         [4, 5, 7])
        self.assertEqual(replay("").stations, ("111",))


if __name__ == "__main__":
    unittest.main()
