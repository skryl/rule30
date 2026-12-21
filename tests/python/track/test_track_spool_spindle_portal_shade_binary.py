from itertools import product
import unittest

from research.track.spool.spindle_portal import controller
from research.track.spool.spindle_portal_shade import CLOCK, PLATE
from research.track.spool.spindle_portal_shade_binary import layout, rank, replay, wall


class BinaryTest(unittest.TestCase):
    def test_independent_records(self):
        n = 6
        q = layout(n, 5)
        for bit in range(n):
            a, b = q.row("0"*n, 0), q.row("0"*bit+"1"+"0"*(n-bit-1), 0)
            self.assertEqual(a.start, -q.port-rank(q.limit))
            diff = {-a.start-j for j, (x, y) in enumerate(zip(a.data, b.data)) if x != y}
            self.assertTrue(diff)
            self.assertTrue(all(22+713*bit <= d < 22+713*(bit+1) for d in diff))
        for bits in ("010110", "111001"):
            c = controller("".join(str(1-int(x)) for x in bits))
            c.append(PLATE[0], 89, CLOCK[::-1]*4)
            c.append(0, rank(q.limit)+1, "")
            self.assertEqual(q.row(bits, 1).data, f"{c.word:0{c.width}b}100")

    def test_all_ranks(self):
        self.assertEqual([rank(k) for k in range(9)], [0, 1, 2, 4, 5, 8, 11, 12, 17])
        for data, a in product(("", "0", "10", "0110", "011011", "101011011101",
                                "1"*32, "011011"*9+"1"), range(2)):
            q = layout(len(data), 7)
            i = data.count(str(1-a))
            _, traces = replay(q, data, a)
            for t in traces:
                with self.subTest(data=data, a=a, k=t.k):
                    m, residual = divmod(i, 1 << t.k)
                    self.assertLess(t.offset, t.period)
                    self.assertTrue(t.trits.startswith(wall(t.k)*m))
                    self.assertEqual(t.loaded[:m+1], "".join(str(j % 2) for j in range(m+1)))
                    self.assertEqual(t.signs[:m+1], "0"*m+str(int(residual == 0)))
                    for j in range(m+1):
                        trit = t.trits[t.period*j+t.offset]
                        pin = trit == "2" if t.ray % 2 else trit != "0"
                        self.assertEqual(int(pin) ^ (t.offset % 2), int(t.signs[j]))
                        side = (t.ray % 2) & (j % 2)
                        self.assertEqual(int(t.neighbors[j]), side)
                        self.assertEqual(int(t.before[j]) ^ int(t.after[j]), side | pin)

    def test_diagnostic_edits(self):
        data = "10101011"*4
        q = layout(len(data), 4)
        _, h = replay(q, data)
        for k in range(1, 5):
            t = h[k-1]
            for m in range((data.count("1") >> k)+1):
                _, g = replay(q, data, edit=("trigger", k, m))
                self.assertEqual(t.after[m] != g[k-1].after[m], t.neighbors[m] == "0")
            _, f = replay(q, data, edit=("memory", k, 0))
            y = f[k-1]
            for j in range((data.count("1") >> k)+1):
                trigger = int(t.signs[j]) ^ (t.offset % 2)
                side = (t.ray % 2) & (1 ^ j % 2)
                self.assertEqual(int(y.neighbors[j]), side)
                self.assertEqual(y.signs[j], t.signs[j])
                self.assertEqual(int(y.before[j]) ^ int(y.after[j]), side | trigger)


if __name__ == "__main__":
    unittest.main()
