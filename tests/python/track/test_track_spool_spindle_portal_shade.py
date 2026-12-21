from itertools import product
import unittest

from research.track.spool.spindle_portal_shade import (
    CLOCK, MARK, PAIR, PLATE, TAIL, layout, replay,
)


class ShadeTest(unittest.TestCase):
    def test_each_state_and_each_trit(self):
        for k in (1, 2, 3, 10):
            board = layout(k)
            self.assertEqual(board.date, 1834+1020*k)
            self.assertEqual(board.cut, 2562+1426*k)
            base = board.row(0, 0, 0)
            self.assertEqual(len(base.data), board.cut+91)
            for a, b, c in product(range(2), repeat=3):
                with self.subTest(k=k, a=a, b=b, c=c):
                    row = board.row(a, b, c)
                    changes = {base.start+j for j, (s, t) in
                               enumerate(zip(base.data, row.data)) if s != t}
                    self.assertEqual(changes, {j for j, bit in
                                     ((-2, a), (-board.cut-89, b),
                                      (-board.cut-90, c)) if bit})
                    h = replay(board, a, b, c)
                    i = 2*k+a
                    self.assertEqual(h.states[:i+1],
                                     tuple(PLATE[j % 2] for j in range(i+1)))
                    self.assertTrue(h.full.startswith(CLOCK*(i+4)+MARK[a]))
                    self.assertTrue(h.divided.startswith(PAIR[b]*k+TAIL[b][a]))
                    d = c ^ (k % 2)
                    self.assertEqual(h.operands, f"{b}{d}")
                    self.assertEqual(h.control, f"{a}0")
                    self.assertEqual(h.written, f"{a ^ b}{1 ^ d ^ (a & b)}")
                    self.assertEqual(int(h.written[::-1], 2), (b+2*c+i+2) % 4)


if __name__ == "__main__":
    unittest.main()
