import unittest
from pathlib import Path
from unittest.mock import patch

from research.general.orbits import orbits
from research.watch_head.feed import watch_head_feed as feed
from research.watch_head.scale.watch_head_scale import Input, seed as upper


class Feed(unittest.TestCase):
    def test_fixed_outward_words_and_upper_records(self):
        a = Input(0, 0)
        b = Input(2, 3, 2, 1, 1, '0110')
        x = feed.seed(a)
        y = feed.seed(b, ('01', '10'))
        self.assertEqual((x.left, x.right), (y.left, y.right))
        self.assertEqual((len(x.left), len(x.right)), (639354, 372))
        for c, row in ((a, x), (b, y)):
            top = upper(c)
            self.assertEqual(row.data[top.start-row.start:], top.data)

    def test_fixed_stride(self):
        self.assertEqual(feed.first_cycle(Input(15, 16)), 8)
        for v in range(185):
            c = Input(v, v)
            m = feed.first_cycle(c)
            self.assertLessEqual(1, m)
            self.assertLess(m, 2944)
            t = feed.stamp(c, m)
            self.assertEqual(t % 5888, 736)
            self.assertEqual(feed.stamp(c, m+2944)-t, 62736640)

    def test_inverse_reference(self):
        target = '10011100'*17
        rail = (3, 2, 1, 0, 2, 0, 3)
        with patch.object(feed, 'PRELOAD', Path('/nonexistent/preload_fast')):
            expected = feed._inverse(target, 51, rail)
        self.assertEqual(feed._inverse(target, 51, rail), expected)
        x = int(expected[::-1], 2)
        mask = (1 << len(target))-1
        for t in range(51):
            y = x + (rail[t % len(rail)] << len(target))
            x ^= ((y >> 1) | (y >> 2)) & mask
        self.assertEqual(x, int(target[::-1], 2))

    def test_ordinary(self):
        _, seq = feed.replay(Input(0, 1))
        self.assertEqual(seq, [(6028, 1, 0), (13162, 0, 1),
                               (20296, 0, 2), (27384, 1, 2)])

    def test_equal_parities_different_decisions(self):
        a, b = Input(3, 2), Input(3, 4)
        self.assertEqual(a.state.next().bits, b.state.next().bits)
        for c, q in ((a, 0), (b, 1)):
            _, seq = feed.replay(c)
            self.assertEqual(seq[-1][1:], (q, 1+q))
            self.assertEqual(seq[-1][0]-seq[0][0], 21310+46*q)

    def test_instructions_and_disabled_gate(self):
        c = Input(1, 2, payload='10')
        _, seq = feed.replay(c, ('01', '10', '00', '11'), stations=4)
        self.assertEqual([s for _, s, _ in seq], [1, 1, 0, 0, 1])
        _, seq = feed.replay(Input(1, 0, k=0))
        self.assertEqual(seq[0][1], 1)

    def test_single_cell_diagnostics(self):
        for tag in ('x', 'y', 'gate'):
            _, seq = feed.replay(Input(0, 1), flip=tag)
            self.assertEqual(seq[-1], (27338, 0, 1))
        for tag in ('first', 'second'):
            _, seq = feed.replay(Input(0, 0), flip=tag)
            self.assertEqual(seq[-1], (27384, 1, 2))

    @unittest.skipUnless(orbits.EXE.is_file() and feed.PRELOAD.is_file(),
                         '195040-tick replay requires the native runners')
    def test_synchronized_amounts(self):
        c = Input(15, 16)
        _, t, a = feed.simultaneous(c)
        _, u, b = feed.simultaneous(c, gate_flip=True)
        self.assertEqual((t, u), (195040, 195040))
        self.assertEqual(a.upper, b.upper)
        self.assertEqual(a.upper.amounts, (199, 66, 148, 148))
        self.assertEqual((a.cycle, a.fifth, a.zero), (8, 8, 0))
        self.assertEqual((b.cycle, b.fifth, b.zero), (8, 0, 1))

    def test_reject(self):
        with self.assertRaises(ValueError):
            feed.seed(Input(0, 2))
        with self.assertRaises(ValueError):
            feed.replay(Input(0, 0), flip='both')
        with self.assertRaises(ValueError):
            feed.seed(Input(0, 0), ('10', '2'))


if __name__ == '__main__':
    unittest.main()
