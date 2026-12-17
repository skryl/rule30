import unittest

from research.watch_head_canal.twin_nor_write.watch_head_canal_twin_nor_write import board, keys, origin, program, replay
from research.cyclic.scan_twin import cyclic_scan_twin as twin


class TwinNorWriteTests(unittest.TestCase):
    def test_all_maps(self):
        from itertools import product
        for f in product(range(4), repeat=4):
            for i in range(4):
                instructions = keys(i, f)
                for j, start in enumerate(twin.TAKE):
                    self.assertEqual(list(twin.cycle(instructions, start))[-1], twin.PLACE[f[j]])

    def test_same_controls(self):
        p = program("D01S")
        a, b = (board(v, p, n=2) for v in ("00", "11"))
        d = origin(len(p), 2)
        self.assertEqual([a.start+i for i, (u, v) in enumerate(zip(a.data, b.data)) if u != v],
                         [d+6, d+10])

    def test_modes(self):
        for pair in ("00", "01", "10", "11"):
            r = replay(pair, "D01S", updates=("0123",)*4, right="1101011101", n=1)
            self.assertEqual([b.heads for b in r.blocks], ["000", "100", "010",
                                                           "100" if pair[1] == "1" else "010"])
            self.assertEqual([b.append for b in r.blocks], ["", "0", "1", str(1-int(pair[1]))])
            self.assertEqual(r.final, pair)

    def test_edits(self):
        r = replay("00", "SS1")
        self.assertEqual([(b.result, b.append) for b in r.blocks], [("10", "1"), ("11", "1"),
                                                                    ("00", "1")])
        self.assertEqual((r.local, r.alarm), (713, 83273))
        for pin in ("a", "b"):
            s = replay("00", "SS1", flips=((2, pin),))
            self.assertEqual((s.local, s.alarm), (None, None))
        s = replay("11", "", flips=((0, "a"), (0, "b")))
        self.assertEqual(s.alarm, 1763)

    def test_scalar(self):
        a = replay("10", "S", updates=["2310"])
        b = replay("10", "S", updates=["2310"], backend="python")
        self.assertEqual((a.blocks, a.tapes, a.alarm), (b.blocks, b.tapes, b.alarm))

    def test_limits(self):
        for bad in ("X", "S2", "00D-1"):
            with self.assertRaises(ValueError):
                replay("00", bad)
        with self.assertRaises(ValueError):
            replay("00", "S", updates=())
        with self.assertRaises(ValueError):
            replay("00", "S", flips=((1, "a"), (1, "a")))


if __name__ == "__main__":
    unittest.main()
