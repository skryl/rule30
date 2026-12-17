import unittest

from research.general.orbits import orbits
from research.watch_head.refund import watch_head_refund as ref
from research.watch_head.refund.watch_head_refund import State, replay


class Refund(unittest.TestCase):
    def test_exteriors_and_single_row_decode(self):
        blank = ref.seed(0)
        for b, d, h in ((0, 0, 1), (2, 1, 0), (0, 3, 1), (7, 0, 3)):
            x = ref.seed(b, d, h)
            self.assertEqual((x.left, x.right), (blank.left, blank.right))
            self.assertEqual((len(x.left), len(x.right)), (1, 372))
            s = ref.decode(x)
            self.assertEqual(s, ref.start(b, d, h))
            self.assertEqual(s.bitmap >> (d+1), h)

    def test_written_address_selects_next_change(self):
        _, a = replay(0, h=0, steps=2)
        _, b = replay(0, h=1, steps=2)
        self.assertEqual([(s.u, s.v) for s in a], [(0, 0), (1, 0), (1, 1)])
        self.assertEqual([(s.u, s.v) for s in b], [(0, 0), (1, 0), (0, 0)])
        self.assertEqual((a[-1].bitmap, b[-1].bitmap), (3, 5))

    def test_high_records(self):
        for h in (0, 1, 2):
            _, a = replay(2, h=4*h, steps=2)
            _, b = replay(2, h=4*h+1, steps=2)
            for s in a+b:
                self.assertEqual(s.bitmap >> 3, h)
            self.assertEqual((a[1].u, a[1].v), (b[1].u, b[1].v))

    def test_immediate_read(self):
        x = ref.seed(0, h=1)
        windows = [(t, 26+t, 1) for t in (46, 50, 138, 141, 142)]
        _, bits = orbits.sample(x, windows)
        self.assertEqual(bits, list('01110'))
        _, seq = replay(0, h=1, steps=3)
        self.assertEqual([s.bitmap for s in seq], [3, 7, 5, 7])
        self.assertEqual(seq[-1], State(1, 0, 7, 1))

    def test_intervening_reservations(self):
        # Address three is released, then reassigned on the ninth block.
        _, t = replay(0, h=7, steps=9)
        self.assertEqual(t[2].bitmap, 17)
        self.assertEqual(t[-1].bitmap, 31)
        for a in t[2:]:
            self.assertEqual(a.bitmap >> 4, 1)
        self.assertTrue(all(not (a.bitmap & 8) for a in t[2:-1]))

    def test_whole_fee(self):
        _, s = replay(3, d=4, h=0, steps=3)
        self.assertEqual(s, [State(7, 3, 31, 4), State(3, 3, 17, 0),
                             State(4, 3, 19, 1), State(4, 4, 19, 0)])

    def test_recurrent_slot(self):
        _, t = replay(0, steps=34)
        self.assertEqual([k for k, s in enumerate(t) if s.level >= 3],
                         [7, 15, 23, 31])
        self.assertEqual([k for k, s in enumerate(t) if s.level == 3], [7, 23])
        self.assertEqual(max(s.u-s.v for s in t), 8)
        self.assertTrue(all(s.phase == k+1 for k, s in enumerate(t)))

    def test_changes(self):
        for h in (1, 3, 7):
            _, edit, seen = ref.diagnose(0, h, 1)
            self.assertEqual((edit, seen), ((50, 76), 141))
        self.assertEqual(ref.diagnose(0, 7, 3)[-1], 419)

    def test_python_reference(self):
        self.assertEqual(replay(0, h=3, steps=6, backend='python')[1],
                         replay(0, h=3, steps=6)[1])

    def test_reject(self):
        for a in [(-1, 0, 0), (1, -1, 0), (1, 0, -2)]:
            with self.assertRaises(ValueError):
                ref.seed(*a)
        with self.assertRaises(ValueError):
            ref.replay(0, steps=-1)
        with self.assertRaises(ValueError):
            ref.diagnose(0, 1, 2)


if __name__ == '__main__':
    unittest.main()
