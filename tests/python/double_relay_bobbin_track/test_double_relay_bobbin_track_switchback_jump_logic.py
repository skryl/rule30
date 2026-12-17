import os
import unittest
from itertools import product

from research.double_relay_bobbin_track.switchback_jump_logic.double_relay_bobbin_track_switchback_jump_logic import (
    DATE, PORT, SEPARATION, board, jump, replay, single, twin, visit,
)


class LogicTests(unittest.TestCase):
    def test_distances(self):
        self.assertEqual(SEPARATION, 9271)
        self.assertGreater(SEPARATION+8, DATE+6)
        self.assertLess(SEPARATION+17+2*1312, 52720-16)

    def test_bad_input(self):
        with self.assertRaises(ValueError):
            twin(0, 1, separation=6000)
        with self.assertRaises(ValueError):
            board(1, 1, 1, program=())
        with self.assertRaises(ValueError):
            board(1, 1, 1, count=0)

    @unittest.skipUnless(os.environ.get("TRACK_JUMP_FULL"), "large western load")
    def test_single(self):
        zero = board(0, 0, 0, count=4)
        for p, a, b in product(range(2), repeat=3):
            x = board(p, a, b, count=4)
            self.assertEqual(x.start, zero.start)
            self.assertEqual([x[k] for k in (19, 20, 25, 26)], [p, p, b, a])
            self.assertEqual(x.data[:-11], zero.data[:-11])
            self.assertEqual(visit(x)[-1][2], a & b if p else 1-(a ^ b))
            for flip in (False, True):
                result = single(p, a, b, count=4, flip=flip)
                out = int(not (a and b)) if p else a ^ b
                self.assertEqual(result.contacts[0], (DATE, 6, 0, out ^ flip, out ^ flip))

    @unittest.skipUnless(os.environ.get("TRACK_JUMP_FULL"), "paired physical trajectories")
    def test_pair(self):
        zero = twin(0, 0)
        for b, c in product(range(2), repeat=2):
            x = twin(b, c)
            self.assertEqual(x.start, zero.start)
            self.assertEqual([x[k] for k in (25, 9296)], [b, c])
            changed = [i+x.start for i, (u, v) in enumerate(zip(zero.data, x.data)) if u != v]
            self.assertEqual(changed, [j for v, j in ((b, 25), (c, 9296)) if v])
            self.assertEqual(visit(x)[-1], (1312, 1329, 1-b))
            self.assertEqual(visit(x, SEPARATION)[-1], (1312, 10600, 1-c))
            for first, second in product((False, True), repeat=2):
                item = replay(b, c, flip_first=first, flip_second=second)
                h = b ^ first
                self.assertEqual(item.contacts[0], (DATE, PORT[1], 0, h, h))
                self.assertEqual(item.contacts[1][:3], ((52720, 98612)[h], PORT[h], h+1))
                self.assertEqual(item.hits[0], (41855, 55425)[h])
                self.assertEqual(item.through, 268212)
                if not first:
                    self.assertEqual(item.contacts[1][3], (1-c) ^ second)
                    z = b ^ (1-c) ^ second
                    self.assertEqual(item.contacts[1][4], z)
                    self.assertEqual(item.contacts[2][1], PORT[z])
                    self.assertEqual(item.hits[1]-item.hits[0], jump.GAPS[b, z])


if __name__ == "__main__":
    unittest.main()
