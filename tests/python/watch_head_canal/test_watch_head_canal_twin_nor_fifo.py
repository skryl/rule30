import unittest

from research.watch_head_canal.twin_nor_fifo.watch_head_canal_twin_nor_fifo import modes, pair, replay, source


class TwinNorFIFOTests(unittest.TestCase):
    def test_dimensions(self):
        for n in (0, 1, 5, 129):
            self.assertEqual(len(source(n, "10")), 9*n+9)
            self.assertEqual(len(modes(n)), 4*n+3)
        self.assertEqual(pair("10"), "10")
        self.assertEqual(pair("00"), "11")

    def test_exhaustion(self):
        for n in (0, 1, 2):
            r = replay(n, "11", m=1, right="1011010100001")
            self.assertEqual(r.generated, "0"*(3*n)+"111")
            self.assertEqual(r.halt_command, 12*n+20)
            self.assertEqual(r.orbit.local, 209*(4*n+3)+86)
            self.assertEqual(r.orbit.alarm, 130*209*(4*n+3)+1763+1677)

    def test_generated_edits(self):
        for target in ("00", "01", "10", "11"):
            r = replay(1, "11", replace=target)
            self.assertEqual(r.pending, "01000011")
            self.assertEqual(r.updated, "010000"+target)
            self.assertEqual(r.generated, "000"+target+"1")
            self.assertEqual(r.orbit.tapes[0], target+"1")
            self.assertEqual(r.orbit.alarm, 191953 if target == "11" else None)

    def test_wake(self):
        for bits in ("00", "10", "01"):
            r = replay(0, bits, replace="11")
            self.assertEqual(r.halt_command, 20)
            self.assertEqual(r.orbit.alarm, 83273)

    def test_order(self):
        for bits in ("00", "01", "10"):
            r = replay(1, bits, commands=67)
            self.assertEqual(r.orbit.tapes[0], bits+"1")
            self.assertEqual(r.orbit.tapes[8:], ("1", "01", "1")*20)
            self.assertIsNone(r.orbit.alarm)

    def test_limits(self):
        with self.assertRaises(ValueError):
            replay(0, "110")
        with self.assertRaises(ValueError):
            replay(-1, "01")
        with self.assertRaises(ValueError):
            replay(0, "00", replace="1Q")


if __name__ == "__main__":
    unittest.main()
