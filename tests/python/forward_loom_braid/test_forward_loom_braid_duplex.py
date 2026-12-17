import unittest

from research.forward_loom_braid.duplex.forward_loom_braid_duplex import board, first, pulse, replay, second, update


class TestBraidDuplex(unittest.TestCase):
    def test_window(self):
        for i in range(32):
            bits = f"{i:05b}"
            x = replay(bits, target="10101", east="010101", right="1110", backend="python")
            self.assertEqual(x.first, update(bits))
            self.assertEqual(x.second, update(x.first))
            self.assertEqual(len(x.raw_second), 1)

    def test_whole_stream(self):
        bits = "00101110100110101"*32
        trace = replay(bits, right="110", east="1010111")
        self.assertEqual((trace.first, trace.second), (update(bits), update(update(bits))))
        self.assertEqual(len(trace.raw_first), len(bits)-2)
        self.assertEqual(len(trace.raw_second), len(bits)-4)

    def test_layout(self):
        x = board("00101")
        y = board("10101")
        self.assertEqual(x.start, -105)
        self.assertEqual(len(x.data), 120)
        self.assertEqual([x.start+i for i, (a, b) in enumerate(zip(x.data, y.data)) if a != b],
                         [0])
        self.assertEqual((first(0), first(1), second(0), first(2)),
                         ((38, -19), (50, -28), (57, -28), (62, -37)))

    def test_causal_edit(self):
        trace = replay("00101")
        self.assertEqual((trace.first, trace.second), ("111", "0"))
        z = pulse("00101")
        self.assertEqual((z.tick, z.site, z.raw_middle, z.raw_second, z.raw_after),
                         (50, -28, 0, 1, 0))

    def test_all_interventions(self):
        changes = []
        for i in range(32):
            x = pulse("101"+f"{i:05b}"+"110", 3, east="1111", right="001", backend="python")
            if x.raw_second != x.raw_after:
                changes.append(i)
        self.assertEqual(len(changes), 15)

    def test_short(self):
        self.assertEqual(replay("00").first, "")
        self.assertEqual(replay("001").first, "1")
        self.assertEqual(replay("0001").second, "")


if __name__ == "__main__":
    unittest.main()
