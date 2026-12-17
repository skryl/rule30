import unittest

from research.double_relay_bobbin_track.quiet_anchor_vane.double_relay_bobbin_track_quiet_anchor_vane import board, clock, data, east, replay


class VaneTest(unittest.TestCase):
    def test_pin(self):
        for n in (0, 1, 17, 32, 125):
            for prefix in ("", "0", "10", "101"):
                left, right = [board(prefix+b, n, n % 2) for b in "01"]
                self.assertEqual(left.start, right.start)
                self.assertEqual(left.data[:-1], right.data[:-1])
                self.assertEqual(left.data[-1]+right.data[-1], "01")
                self.assertEqual(data(prefix+"0", n) ^ data(prefix+"1", n), 1 << (2*n))

    def test_gate(self):
        for w in clock(3).order:
            t = replay(w)
            self.assertEqual(t.pin, 4930)
            self.assertEqual(t.launch, (17, 4913))
            self.assertEqual(t.first, 12311 if int(w[-1]) ^ t.carry else None)
            self.assertEqual(t.edits, (None if t.first else 12311,)*18)

    def test_cycles(self):
        for w in ("1", "00", "011", "1110"):
            trace = replay(w, cycles=4, edits=(0, 1, 5))
            period = 2**len(w)
            self.assertEqual(trace.read, trace.read[:period]*4+trace.read[:2])

    def test_eastern_return(self):
        for w in clock(2).order:
            for t in (512, 1024, 16384):
                self.assertEqual(east(w, 17, 3, t), w)

    def test_errors(self):
        with self.assertRaises(ValueError):
            replay("0", cycles=0)
        with self.assertRaises(ValueError):
            replay("0", edits=(10,))
        with self.assertRaises(ValueError):
            data("01", -1)
        with self.assertRaises(ValueError):
            east("01", 17, 3, 3)


if __name__ == "__main__":
    unittest.main()
