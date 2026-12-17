import unittest

from research.watch_head_canal.twin_nor_dial.watch_head_canal_twin_nor_dial import replay, time


class TwinNorDialTests(unittest.TestCase):
    def test_common_schedule(self):
        self.assertEqual([time(k) for k in range(15)],
                         [0, 1, 2, 20, 22, 164, 165, 166, 167, 168, 169, 221, 226, 233, 234])
        self.assertTrue(all(time(k) < time(k+1) for k in range(400)))

    def test_all_inputs(self):
        for bits, w in zip(("00", "01", "10", "11"), ("1110", "0110", "1100", "0100")):
            r = replay(bits, (), right="11001111", commands=310)
            self.assertEqual(r.tapes[0], w)
            if bits[0] == "1":
                self.assertEqual(r.tapes[11:], ("1", "01", "1")*100)
                self.assertIsNone(r.absolute)
            else:
                self.assertEqual(len(r.tapes)-1, 14 if bits[1] == "0" else 11)
                self.assertEqual(r.tapes[-1], "")

    def test_produced(self):
        for bits, local, absolute in (("00", 378, 17922), ("01", None, None),
                                      ("10", 391, 17935), ("11", 378, 17922)):
            r = replay(bits, ("1201",))
            self.assertEqual((r.local, r.absolute), (local, absolute))

    def test_diagnostic(self):
        r = replay("00", ("1201",), flips=((1, "b"),))
        self.assertEqual((r.local, r.absolute), (391, 17935))
        r = replay("00", ("1201",), flips=((1, "a"),))
        self.assertEqual((r.local, r.absolute), (None, None))

    def test_scalar(self):
        a = replay("10", ("1201",))
        b = replay("10", ("1201",), backend="python")
        self.assertEqual((a.tapes, a.absolute), (b.tapes, b.absolute))

    def test_limits(self):
        with self.assertRaises(ValueError):
            replay("00", (), commands=13)


if __name__ == "__main__":
    unittest.main()
