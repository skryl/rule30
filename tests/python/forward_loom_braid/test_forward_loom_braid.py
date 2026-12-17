import unittest

from research.forward_loom_braid.overview.forward_loom_braid import GATES, WORDS, board, replay
from research.general.recurrent.recurrent import _evolve


class TestBraid(unittest.TestCase):
    def test_one_site(self):
        code = [(7, 0), (14, 1)]
        a, b = (board(i, "00101", code) for i in (0, 1))
        self.assertEqual(a.start, b.start)
        self.assertEqual([a.start+j for j, pair in enumerate(zip(a.data, b.data))
                          if pair[0] != pair[1]], [7])

    def test_physical_closure(self):
        for i, x in enumerate(WORDS):
            d, g, h, b = map(int, f"{i:04b}")
            for east in range(4):
                z = (east << 9) | x
                for v in (0, 1):
                    nxt = _evolve((z << 14) | (1180+v), 8) & 511
                    self.assertEqual(nxt, WORDS[8*(d ^ ((1-g) & h))+4*h+2*b+(b ^ v)])
                    if h:
                        continue
                    for f, q in enumerate(GATES):
                        nxt = _evolve((z << 22) | (q ^ v), 12) & 511
                        out = f >> (2*d+b) & 1
                        self.assertEqual(nxt, WORDS[8*out+4+v])

    def test_gate_and_intervention(self):
        for f in range(16):
            for a in (0, 1):
                for b in (0, 1):
                    for flip in (False, True):
                        _, frames = replay(a, "101"+str(b), [(f, 1)], flip=flip)
                        self.assertEqual(frames[-2].latch, a)
                        self.assertEqual(frames[-1].latch, f >> (2*a+(b ^ flip)) & 1)
                        self.assertEqual(frames[-1].pin, 1)

    def test_long_stream_then_all_gates(self):
        code = [(f, f % 2) for f in range(16)]
        data = "01101001"*8+"1"
        for a in (0, 1):
            _, frames = replay(a, data, code, right="101")
            for j, bit in enumerate(data):
                z = frames[4*j+1]
                self.assertEqual((z.t, z.j, z.latch, z.pin), (32*j+8, -24*j-6, a, int(bit)))
            self.assertEqual(frames[-1].t, 32*64+8+16*12)

    def test_scalar(self):
        _, frames = replay(1, "11", [(7, 0), (6, 1)], backend="python")
        self.assertEqual(frames[-1].latch, 0)


if __name__ == "__main__":
    unittest.main()
