import unittest

from research.penta.post.penta_post import polarity, trace
from research.penta.post_meter.penta_post_meter import echo, sparse
from research.general.rule30.rule30 import words


class PostMeter(unittest.TestCase):
    def test_delays(self):
        d = 16
        for k in (1, 2, 4):
            for j in range(2*k, d+1):
                row = echo(d, j)
                self.assertEqual(trace(row, 2*d)[d:], "0"*(d+1))
                east = list(row.cone(k, k, 2*d))
                self.assertEqual(east[d+k:d+j-k+1], [(0,)]*(j-2*k)+[(1,)])

    def test_sparse(self):
        def mask(history):
            return int(history[-1:]+history[-2:-1] == "11")

        dates = [1, 4, 7, 11]
        free = "001100110011"
        for bits in words(len(dates)):
            selected = dates[:len(bits)]
            row = sparse(selected, bits, free, mask)
            q = trace(row, len(free)-1)
            for n, i in enumerate(selected):
                self.assertEqual(int(q[i]) ^ mask(q[:i]), int(bits[n]))
                self.assertEqual(int(q[i]) ^ polarity(q[:i], 0), row[-i])
            for i in range(len(free)):
                if i not in selected:
                    self.assertEqual(row[-i], int(free[i]))


if __name__ == "__main__":
    unittest.main()
